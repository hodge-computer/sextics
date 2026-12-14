import HodgeComputer.Constructions.CechDeRham.CechRefinement
import HodgeComputer.Constructions.CechDeRham.CurveTrace
import HodgeComputer.Constructions.CechDeRham.PurityLocal
import HodgeComputer.Constructions.CechDeRham.Local
import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Kaehler.Basic
import HodgeComputer.Constructions.CechDeRham.Complex

section

/-!
# Refinement on the complement of the marked point

Two affine families on a separated scheme with the same union compute the
coherent cohomology of that open subscheme. We compare their complexes with
the complexes of the induced covers of the union. On cochains this comparison
is simply pullback along the open immersion, so it preserves the actual
restriction maps on intersections.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidencePointRefinement

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham

universe u
variable {K : Type u} [CommRing K] {X : Scheme.{u}}
  (sX : X ⟶ Spec (CommRingCat.of K)) {m n : ℕ}
  (V : Fin m → X.Opens) (V' : Fin n → X.Opens)
  (ρ : Fin n → Fin m) (hρ : ∀ i, V' i ≤ V (ρ i)) (p : ℕ)

include hρ in
theorem inter_le {q : ℕ} (α : Fin (q + 1) → Fin n) :
    opensInter V' α ≤ opensInter V (ρ ∘ α) :=
  le_iInf fun k ↦ (opensInter_le V' α k).trans (hρ (α k))

/-- Refinement of ordered Čech cochains on a family of opens. -/
def cochainMap (q : ℕ) : cechObj sX V p q →ₗ[K] cechObj sX V' p q where
  toFun x α := deRhamSecRes sX (inter_le V V' ρ hρ α) p (x (ρ ∘ α))
  map_add' _ _ := by funext α; exact map_add _ _ _
  map_smul' k x := by funext α; exact map_smul _ k (x (ρ ∘ α))

theorem cochainMap_diff (q : ℕ) (x : cechObj sX V p q) :
    cechDiff sX V' p q (cochainMap sX V V' ρ hρ p q x) =
      cochainMap sX V V' ρ hρ p (q + 1) (cechDiff sX V p q x) := by
  funext α
  change (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val •
    deRhamSecRes sX _ p (deRhamSecRes sX _ p (x _))) =
    deRhamSecRes sX _ p (∑ i : Fin (q + 2), (-1 : ℤ) ^ i.val • deRhamSecRes sX _ p (x _))
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]
  rfl

def formComplexMap : KChainMap (cechCohomComplex sX V p) (cechCohomComplex sX V' p) where
  f i := match i with
    | Int.ofNat q => cochainMap sX V V' ρ hρ p q
    | Int.negSucc _ => 0
  comm i := match i with
    | Int.ofNat q => LinearMap.ext (cochainMap_diff sX V V' ρ hρ p q)
    | Int.negSucc 0 => LinearMap.ext fun _ => by
      change 0 = cochainMap sX V V' ρ hρ p 0 0
      exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

section Open

variable (U : X.Opens)

private def toOpen :
    KChainMap (cechCohomComplex sX V p)
      (cechCohomComplex (U.ι ≫ sX) (fun i => U.ι ⁻¹ᵁ V i) p) where
  f i := match i with
    | Int.ofNat q => cechPullback (f := U.ι) rfl (fun _ => le_rfl) p q
    | Int.negSucc _ => 0
  comm i := match i with
    | Int.ofNat q => LinearMap.ext (cechDiff_cechPullback (f := U.ι) rfl (fun _ => le_rfl) p q)
    | Int.negSucc 0 => LinearMap.ext fun _ => by
      change 0 = cechPullback (sX := sX) (f := U.ι) rfl (W := V)
        (V := fun i => U.ι ⁻¹ᵁ V i) (fun _ => le_rfl) p 0 0
      exact (map_zero _).symm
    | Int.negSucc (_ + 1) => LinearMap.ext fun _ => rfl

private theorem toOpen_isQuasiIso (h : ∀ i, V i ≤ U) :
    (toOpen sX V p U).IsQuasiIso := by
  apply KChainMap.isQuasiIso_of_bijective
  intro i
  cases i with
  | negSucc _ => exact ⟨fun _ _ _ => rfl, fun _ => ⟨PUnit.unit, rfl⟩⟩
  | ofNat q =>
    let W := fun i => U.ι ⁻¹ᵁ V i
    have hb (α : Fin (q + 1) → Fin m) :
        Function.Bijective (deRhamMap (secPullback (sY := sX) (f := U.ι) rfl
          (opensInter_preimage_le U.ι (W := V) (V := W) (fun _ => le_rfl) α)) p) := by
      have heq : opensInter W α = U.ι ⁻¹ᵁ opensInter V α := by
        ext x
        change x ∈ opensInter W α ↔ U.ι x ∈ opensInter V α
        rw [mem_opensInter, mem_opensInter]
        rfl
      suffices ∀ (O : U.toScheme.Opens) (_ : O = U.ι ⁻¹ᵁ opensInter V α)
          (ho : O ≤ U.ι ⁻¹ᵁ opensInter V α),
          Function.Bijective (deRhamMap (secPullback (sY := sX) (f := U.ι) rfl ho) p) from
        this _ heq _
      rintro _ rfl _
      exact deRhamMap_openImmersion_bijective sX U _ (opensInter_le_of_le h α) p
    constructor
    · intro x y hxy
      funext α
      exact (hb α).injective (congrFun hxy α)
    · intro y
      choose x hx using fun α => (hb α).surjective (y α)
      exact ⟨x, funext hx⟩

end Open

variable [X.IsSeparated] (hV : ∀ i, IsAffineOpen (V i)) (hV' : ∀ i, IsAffineOpen (V' i))
  (h : (⨆ i, V' i) = ⨆ i, V i)

include hV hV' h in
/-- Refinement preserves the coherent complex up to quasi-isomorphism even
when the two families cover only a common open subscheme. -/
theorem formComplexMap_isQuasiIso : (formComplexMap sX V V' ρ hρ p).IsQuasiIso := by
  let U := ⨆ i, V i
  have h₁ : ∀ i, V i ≤ U := le_iSup V
  have h₂ : ∀ i, V' i ≤ U := fun i => (hρ i).trans (h₁ _)
  let A := FinAffineCover.ofOpensFamily V h₁ hV rfl
  let A' := FinAffineCover.ofOpensFamily V' h₂ hV' h
  let r : Refinement A A' := ⟨ρ, fun i => U.ι.preimage_mono (hρ i)⟩
  have he : (toOpen sX V' p U).comp (formComplexMap sX V V' ρ hρ p) =
      (r.formComplexMap (sX := U.ι ≫ sX) p).comp (toOpen sX V p U) := by
    apply KChainMap.ext
    intro i
    cases i with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat q =>
      refine LinearMap.ext fun (x : cechObj sX V p q) => ?_
      funext α
      exact (deRhamSecRes_secPullback (sX := sX) (f := U.ι) rfl
        (inter_le V V' ρ hρ α) (r.inter_le α)
        (opensInter_preimage_le U.ι (W := V') (V := A'.open_) (fun _ => le_rfl) α)
        (opensInter_preimage_le U.ι (W := V) (V := A.open_) (fun _ => le_rfl) (ρ ∘ α))
        p (x (ρ ∘ α))).symm
  refine KChainMap.isQuasiIso_of_comp_left ?_ (toOpen_isQuasiIso sX V' p U h₂)
  rw [he]
  exact (r.formComplexMap_isQuasiIso (U.ι ≫ sX) p).comp (toOpen_isQuasiIso sX V p U h₁)

include hV hV' h in
/-- In degree two, a cocycle which becomes a boundary on a refinement
was already a boundary on the original family. -/
theorem exact_of_refinement (x : cechObj sX V p 2) (hx : cechDiff sX V p 2 x = 0)
    (hb : ∃ b : cechObj sX V' p 1, cechDiff sX V' p 1 b = cochainMap sX V V' ρ hρ p 2 x) :
    ∃ b : cechObj sX V p 1, cechDiff sX V p 1 b = x := by
  let C := cechCohomComplex sX V p
  let D := cechCohomComplex sX V' p
  let φ := formComplexMap sX V V' ρ hρ p
  apply (C.mem_boundaries_succ_iff 1 x).mp
  apply (C.mkH_eq_zero_iff 2 x hx).mp
  apply (formComplexMap_isQuasiIso sX V V' ρ hρ p hV hV' h 2).injective
  rw [map_zero]
  refine (φ.mapH_mkH 2 x hx).trans ?_
  apply (D.mkH_eq_zero_iff 2 _ _).mpr
  exact (D.mem_boundaries_succ_iff 1 (φ.f 2 x)).mpr hb

end CycleQ2IncidencePointRefinement
end

#print axioms CycleQ2IncidencePointRefinement.exact_of_refinement

end

section

/-!
## Values of ordered Čech cochains over a common open

Use labels carrying their containment proofs to compare sections on one
fixed open. In low degrees the Čech differential becomes an alternating
sum on tuples, including tuples with repeated labels.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidencePointSupport

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham

variable {K : Type} [CommRing K] {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {m p q : ℕ} {V : Fin m → X.Opens} {O P : X.Opens}

abbrev Label (V : Fin m → X.Opens) (O : X.Opens) := {i : Fin m // O ≤ V i}

def smaller (h : P ≤ O) (i : Label V O) : Label V P := ⟨i.val, h.trans i.property⟩

def labels (V : Fin m → X.Opens) (α : Fin (q + 1) → Fin m) :
    Fin (q + 1) → Label V (opensInter V α) := fun a ↦ ⟨α a, opensInter_le V α a⟩

/-- Evaluate a tuple of a Čech cochain over the given common open. -/
def value (w : cechObj sX V p q) (α : Fin (q + 1) → Label V O) : deRhamSec sX O p :=
  deRhamSecRes sX (show O ≤ opensInter V (Subtype.val ∘ α) from
    le_iInf fun i ↦ (α i).property) p (w _)

theorem value_zero (α : Fin (q + 1) → Label V O) :
    value (0 : cechObj sX V p q) α = 0 :=
  map_zero _

theorem value_sub (w w' : cechObj sX V p q) (α : Fin (q + 1) → Label V O) :
    value (w - w') α = value w α - value w' α :=
  map_sub _ _ _

theorem value_res (w : cechObj sX V p q) (h : P ≤ O) (α : Fin (q + 1) → Label V O) :
    deRhamSecRes sX h p (value w α) = value w (smaller h ∘ α) :=
  deRhamSecRes_comp_apply sX _ _ p _

theorem value_labels (w : cechObj sX V p q) (α : Fin (q + 1) → Fin m) :
    value w (labels V α) = w α := by
  change deRhamSecRes sX (le_refl (opensInter V α)) p (w α) = _
  rw [deRhamSecRes_id]
  rfl

theorem value_ext {w w' : cechObj sX V p q}
    (h : ∀ {O} (α : Fin (q + 1) → Label V O), value w α = value w' α) : w = w' := by
  funext α
  rw [← value_labels w α, ← value_labels w' α, h]

theorem value_diff (w : cechObj sX V p q) (α : Fin (q + 2) → Label V O) :
    value (cechDiff sX V p q w) α =
      ∑ k : Fin (q + 2), (-1 : ℤ)^k.val • value w (α ∘ k.succAbove) := by
  let β := Subtype.val ∘ α
  have h : O ≤ opensInter V β := le_iInf fun i ↦ (α i).property
  change deRhamSecRes sX h p
    (∑ k : Fin (q + 2), (-1 : ℤ)^k.val •
      deRhamSecRes sX (opensInter_le_face V β k) p (w (β ∘ k.succAbove))) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_zsmul, deRhamSecRes_comp_apply]
  rfl

theorem value_ext0 {w w' : cechObj sX V p 0}
    (h : ∀ {O} (i : Label V O), value w ![i] = value w' ![i]) : w = w' := by
  apply value_ext
  intro O α
  have he : α = ![α 0] := by funext a; fin_cases a; rfl
  rw [he]
  apply h

theorem value_diff0 (w : cechObj sX V p 0) (i j : Label V O) :
    value (cechDiff sX V p 0 w) ![i,j] =
      value w ![j] - value w ![i] := by
  have h0 : ![i,j] ∘ (0 : Fin 2).succAbove = ![j] := by
    funext a; fin_cases a; rfl
  have h1 : ![i,j] ∘ (1 : Fin 2).succAbove = ![i] := by
    funext a; fin_cases a; rfl
  rw [value_diff, Fin.sum_univ_two, h0, h1]
  norm_num [sub_eq_add_neg]

theorem value_ext1 {w w' : cechObj sX V p 1}
    (h : ∀ {O} (i j : Label V O), value w ![i,j] = value w' ![i,j]) : w = w' := by
  apply value_ext
  intro O α
  have he : α = ![α 0,α 1] := by funext a; fin_cases a <;> rfl
  rw [he]
  apply h

theorem value_diff1 (w : cechObj sX V p 1) (i j k : Label V O) :
    value (cechDiff sX V p 1 w) ![i,j,k] =
      value w ![j,k] - value w ![i,k] + value w ![i,j] := by
  have h0 : ![i,j,k] ∘ (0 : Fin 3).succAbove = ![j,k] := by
    funext a; fin_cases a <;> rfl
  have h1 : ![i,j,k] ∘ (1 : Fin 3).succAbove = ![i,k] := by
    funext a; fin_cases a <;> rfl
  have h2 : ![i,j,k] ∘ (2 : Fin 3).succAbove = ![i,j] := by
    funext a; fin_cases a <;> rfl
  rw [value_diff, Fin.sum_univ_three, h0, h1, h2]
  norm_num [sub_eq_add_neg]

theorem value_ext2 {w w' : cechObj sX V p 2}
    (h : ∀ {O} (i j k : Label V O), value w ![i,j,k] = value w' ![i,j,k]) : w = w' := by
  apply value_ext
  intro O α
  have he : α = ![α 0,α 1,α 2] := by funext a; fin_cases a <;> rfl
  rw [he]
  apply h

theorem value_diff2 (w : cechObj sX V p 2) (i j k l : Label V O) :
    value (cechDiff sX V p 2 w) ![i,j,k,l] =
      value w ![j,k,l] - value w ![i,k,l] + value w ![i,j,l] - value w ![i,j,k] := by
  have h0 : ![i,j,k,l] ∘ (0 : Fin 4).succAbove = ![j,k,l] := by
    funext a; fin_cases a <;> rfl
  have h1 : ![i,j,k,l] ∘ (1 : Fin 4).succAbove = ![i,k,l] := by
    funext a; fin_cases a <;> rfl
  have h2 : ![i,j,k,l] ∘ (2 : Fin 4).succAbove = ![i,j,l] := by
    funext a; fin_cases a <;> rfl
  have h3 : ![i,j,k,l] ∘ (3 : Fin 4).succAbove = ![i,j,k] := by
    funext a; fin_cases a <;> rfl
  rw [value_diff, Fin.sum_univ_four, h0, h1, h2, h3]
  norm_num [sub_eq_add_neg]

theorem value_ext3 {w w' : cechObj sX V p 3}
    (h : ∀ {O} (i j k l : Label V O), value w ![i,j,k,l] = value w' ![i,j,k,l]) : w = w' := by
  apply value_ext
  intro O α
  have he : α = ![α 0,α 1,α 2,α 3] := by funext a; fin_cases a <;> rfl
  rw [he]
  apply h

theorem value_diff3 (w : cechObj sX V p 3) (i j k l r : Label V O) :
    value (cechDiff sX V p 3 w) ![i,j,k,l,r] =
      value w ![j,k,l,r] - value w ![i,k,l,r] + value w ![i,j,l,r]
        - value w ![i,j,k,r] + value w ![i,j,k,l] := by
  have h0 : ![i,j,k,l,r] ∘ (0 : Fin 5).succAbove = ![j,k,l,r] := by
    funext a; fin_cases a <;> rfl
  have h1 : ![i,j,k,l,r] ∘ (1 : Fin 5).succAbove = ![i,k,l,r] := by
    funext a; fin_cases a <;> rfl
  have h2 : ![i,j,k,l,r] ∘ (2 : Fin 5).succAbove = ![i,j,l,r] := by
    funext a; fin_cases a <;> rfl
  have h3 : ![i,j,k,l,r] ∘ (3 : Fin 5).succAbove = ![i,j,k,r] := by
    funext a; fin_cases a <;> rfl
  have h4 : ![i,j,k,l,r] ∘ (4 : Fin 5).succAbove = ![i,j,k,l] := by
    funext a; fin_cases a <;> rfl
  rw [value_diff, Fin.sum_univ_five, h0, h1, h2, h3, h4]
  norm_num [sub_eq_add_neg]

end CycleQ2IncidencePointSupport
end

end

section

/-!
## Comparing equations near a reduced intersection point

A set of equations spanning the cotangent space of a closed point
generates its ideal on a basic open containing that point. Two such
sets admit a common basic open. We record the comparison for every
ring map inverting the chosen denominator.
-/

set_option autoImplicit false

namespace CycleQ2IncidencePointTrace

open scoped Pointwise

variable {A : Type} [CommRing A] (m : Ideal A)

/-- Spanning modulo the square expressed in terms of the equations. -/
theorem span_sup_sq {ι : Type} (t : ι → m)
    (ht : Submodule.span (A ⧸ m) (Set.range (m.toCotangent ∘ t)) = ⊤) :
    Ideal.span (Set.range (m.subtype ∘ t)) ⊔ m ^ 2 = m := by
  have he : (Submodule.span A (Set.range t)).map m.toCotangent = ⊤ := by
    rw [Submodule.map_span, ← Set.range_comp]
    rw [← (Submodule.restrictScalars_injective A ..).eq_iff,
      Submodule.restrictScalars_span] at ht
    · simpa using ht
    · exact Ideal.Quotient.mk_surjective
  rw [Ideal.span, Set.range_comp, ← Submodule.map_span, ← Ideal.map_toCotangent_ker,
    ← Submodule.map_sup, ← Submodule.comap_map_eq, he, Submodule.comap_top,
    Submodule.map_top, Submodule.range_subtype]

section Point

open scoped KaehlerDifferential

variable {k : Type} [CommRing k] [Algebra k A] (e : A →ₐ[k] k) (hm : ∀ x, x ∈ m ↔ e x = 0)

private def difference (x : A) : m :=
  ⟨x - algebraMap k A (e x), (hm _).mpr (by rw [map_sub, e.commutes, Algebra.algebraMap_self_apply,
    sub_self])⟩

/-- At a rational point, subtracting the value gives the first-order
part of a function in the cotangent space. -/
private def pointDerivation : Derivation k A m.Cotangent where
  toFun x := m.toCotangent (difference m e hm x)
  map_add' x y := by
    rw [← map_add]
    congr 1
    ext
    simp only [difference, Submodule.coe_add, map_add]
    abel
  map_smul' c x := by
    change m.toCotangent (difference m e hm (c • x)) = c • _
    rw [← IsScalarTower.algebraMap_smul A c (m.toCotangent (difference m e hm x)),
      ← m.toCotangent.map_smul]
    congr 1
    ext
    simp only [difference, Submodule.coe_smul_of_tower, Algebra.smul_def, map_mul,
      e.commutes, Algebra.algebraMap_self_apply, mul_sub]
  map_one_eq_zero' := by
    change m.toCotangent (difference m e hm 1) = 0
    rw [Ideal.toCotangent_eq_zero]
    simp [difference]
  leibniz' x y := by
    change m.toCotangent (difference m e hm (x * y)) =
      x • m.toCotangent (difference m e hm y) + y • m.toCotangent (difference m e hm x)
    rw [← map_smul, ← map_smul, ← map_add, Ideal.toCotangent_eq, pow_two]
    have h := Ideal.mul_mem_mul (difference m e hm x).prop (difference m e hm y).prop
    convert (m * m).neg_mem h using 1
    simp only [difference, Submodule.coe_add, Submodule.coe_smul_of_tower, smul_eq_mul, map_mul]
    ring

include hm in
/-- Spanning of Kähler differentials at a rational point gives
spanning of the actual point ideal modulo its square. -/
theorem cotangent_span_of_differentials {ι : Type} (t : ι → m)
    (ht : Submodule.span A (Set.range (fun i => KaehlerDifferential.D k A (t i : A))) ⊔
      m • (⊤ : Submodule A Ω[A⁄k]) = ⊤) :
    Submodule.span (A ⧸ m) (Set.range (m.toCotangent ∘ t)) = ⊤ := by
  let q := (pointDerivation m e hm).liftKaehlerDifferential
  have hq (x : m) : q (KaehlerDifferential.D k A (x : A)) = m.toCotangent x := by
    unfold q
    rw [Derivation.liftKaehlerDifferential_comp_D]
    change m.toCotangent (difference m e hm x) = m.toCotangent x
    congr 1
    ext
    simp [difference, (hm x).mp x.prop]
  have hr : LinearMap.range q = ⊤ := by
    refine LinearMap.range_eq_top.mpr ?_
    intro z
    obtain ⟨x, rfl⟩ := m.toCotangent_surjective z
    exact ⟨_, hq x⟩
  have hz : m • (⊤ : Submodule A m.Cotangent) = ⊥ :=
    eq_bot_iff.mpr (Submodule.smul_le.mpr fun _ hx z _ => Ideal.Cotangent.smul_eq_zero_of_mem hx z)
  have h := congrArg (Submodule.map q) ht
  have he : q ∘ (fun i => KaehlerDifferential.D k A (t i : A)) = m.toCotangent ∘ t :=
    funext fun i => hq (t i)
  rw [Submodule.map_sup, Submodule.map_smul'', Submodule.map_top, hr, hz, sup_bot_eq,
    Submodule.map_span, ← Set.range_comp, he] at h
  rw [← (Submodule.restrictScalars_injective A ..).eq_iff, Submodule.restrictScalars_span]
  · simpa using h
  · exact Ideal.Quotient.mk_surjective

end Point

variable [IsNoetherianRing A] [m.IsPrime]

private theorem generate_near {I : Ideal A} (hI : I ⊔ m ^ 2 = m) :
    ∃ s : A, s ∉ m ∧ ∀ {B : Type} [CommRing B] (f : A →+* B), IsUnit (f s) → I.map f = m.map f := by
  have hl : I ≤ m := le_sup_left.trans hI.le
  have hr : m ≤ I ⊔ m • m := by rw [smul_eq_mul, ← pow_two, hI]
  obtain ⟨s, hs, h⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    (IsNoetherian.noetherian m) le_rfl hr
  refine ⟨s, ?_, ?_⟩
  · intro hm
    exact ‹m.IsPrime›.one_notMem (by simpa using m.sub_mem hm hs)
  · intro B _ f hu
    refine le_antisymm (Ideal.map_mono hl) (Ideal.map_le_iff_le_comap.mpr ?_)
    intro x hx
    have hsx : s * x ∈ I := h (Submodule.smul_mem_pointwise_smul x s m hx)
    apply ((I.map f).unit_mul_mem_iff_mem hu).mp
    rw [← map_mul]
    exact Ideal.mem_map_of_mem f hsx

/-- The images of both ideals agree with the point ideal whenever
the image of the common denominator is a unit. -/
theorem map_eq_near {I J : Ideal A} (hI : I ⊔ m ^ 2 = m) (hJ : J ⊔ m ^ 2 = m) :
    ∃ s : A, s ∉ m ∧ ∀ {B : Type} [CommRing B] (f : A →+* B),
      IsUnit (f s) → I.map f = m.map f ∧ J.map f = m.map f := by
  obtain ⟨s, hs, e⟩ := generate_near m hI
  obtain ⟨t, ht, e'⟩ := generate_near m hJ
  refine ⟨s * t, ‹m.IsPrime›.mul_notMem hs ht, ?_⟩
  intro B _ f hu
  rw [map_mul, IsUnit.mul_iff] at hu
  exact ⟨e f hu.1, e' f hu.2⟩

/-- Applied to the local symbols, the two ordered triples cut out
the same scheme on the chosen basic open. -/
theorem span_eq_near (t u : Fin 3 → m)
    (ht : Submodule.span (A ⧸ m) (Set.range (m.toCotangent ∘ t)) = ⊤)
    (hu : Submodule.span (A ⧸ m) (Set.range (m.toCotangent ∘ u)) = ⊤) :
    ∃ s : A, s ∉ m ∧ ∀ {B : Type} [CommRing B] (f : A →+* B), IsUnit (f s) →
      Ideal.span (Set.range (fun i => f (t i))) = Ideal.span (Set.range (fun i => f (u i))) := by
  obtain ⟨s, hs, h⟩ := map_eq_near m (span_sup_sq m t ht) (span_sup_sq m u hu)
  refine ⟨s, hs, ?_⟩
  intro B _ f hf
  obtain ⟨h₁, h₂⟩ := h f hf
  have e := h₁.trans h₂.symm
  rw [Ideal.map_span, Ideal.map_span, ← Set.range_comp, ← Set.range_comp] at e
  exact e

end CycleQ2IncidencePointTrace

#print axioms CycleQ2IncidencePointTrace.span_eq_near

#print axioms CycleQ2IncidencePointTrace.cotangent_span_of_differentials

end

section

/-!
## Descent for separated supports in coherent degree three

A degree-three class with support consists of a closed ambient cochain and
a primitive on the complement. On each affine chart, subtract the primitive
obtained by inserting the chart at the beginning. The resulting local
degree-two classes detect the supported class if every intersection of
distinct charts lies in the complement. The proof keeps the repeated tuples
of the ordered Čech complex and corrects them explicitly.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidencePointSupport

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham

variable {K : Type} [Field K] {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {p q : ℕ} {O P : X.Opens}

/-- A finite affine cover and a complementary family subordinate to it. -/
structure Charts (X : Scheme.{0}) where
  U : FinAffineCover X
  n : ℕ
  V : Fin n → X.Opens
  affine : ∀ a, IsAffineOpen (V a)
  r : Fin n → Fin U.m
  le : ∀ a, V a ≤ U.open_ (r a)

theorem value_res_eq {m : ℕ} {V : Fin m → X.Opens} (w : cechObj sX V p q)
    {h : P ≤ O} {α : Fin (q + 1) → Label V O} {β : Fin (q + 1) → Label V P}
    (e : ∀ k, (α k).val = (β k).val) :
    deRhamSecRes sX h p (value w α) = value w β := by
  rw [value_res]
  exact congrArg (value w) (show smaller h ∘ α = β from funext fun k ↦ Subtype.ext (e k))

namespace Charts
variable (A : Charts X)

/-- Distinct ambient charts can meet only off the support. -/
def Separating : Prop :=
  ∀ i j, i ≠ j → A.U.open_ i ⊓ A.U.open_ j ≤ ⨆ a, A.V a

abbrev pieces (P : X.Opens) : Fin A.n → X.Opens := fun a ↦ P ⊓ A.V a

def up (a : Label A.V O) : Label A.U.open_ O := ⟨A.r a.val, a.property.trans (A.le _)⟩

def down (h : O ≤ P) (a : Label A.V O) : Label (A.pieces P) O :=
  ⟨a.val, le_inf h a.property⟩

def ambient (i : Fin A.U.m) {O} (a : Label (A.pieces (A.U.open_ i)) O) :
    Label A.U.open_ O := ⟨i, a.property.trans inf_le_left⟩

def proj (P : X.Opens) (a : Label (A.pieces P) O) : Label A.V O :=
  ⟨a.val, a.property.trans inf_le_right⟩

def restrict (w : cechObj sX A.U.open_ p q) : cechObj sX A.V p q := fun α ↦
  deRhamSecRes sX (show opensInter A.V α ≤ opensInter A.U.open_ (A.r ∘ α) from
    le_iInf fun k ↦ (opensInter_le A.V α k).trans (A.le _)) p (w _)

theorem restrict_value (w : cechObj sX A.U.open_ p q) (α : Fin (q + 1) → Label A.V O) :
    value (A.restrict w) α = value w (A.up ∘ α) :=
  deRhamSecRes_comp_apply sX _ _ p _

variable (w : cechObj sX A.U.open_ p 3) (v : cechObj sX A.V p 2)

/-- Local representative on the complement in the chart indexed by i. -/
def residue (i : Fin A.U.m) : cechObj sX (A.pieces (A.U.open_ i)) p 2 := fun α ↦
  let a := labels (A.pieces (A.U.open_ i)) α
  let b := A.proj (A.U.open_ i) ∘ a
  value v b - value w ![A.ambient i (a 0), A.up (b 0), A.up (b 1), A.up (b 2)]

theorem residue_value (i : Label A.U.open_ O) (a b c : Label A.V O) :
    value (A.residue w v i.val)
      ![A.down i.property a, A.down i.property b, A.down i.property c] =
      value v ![a,b,c] - value w ![i,A.up a,A.up b,A.up c] := by
  unfold value
  unfold residue
  rw [map_sub]
  refine congrArg₂ (· - ·) ?_ ?_
  · exact value_res_eq v (β := ![a,b,c]) (by intro k; fin_cases k <;> rfl)
  · exact value_res_eq w (β := ![i,A.up a,A.up b,A.up c]) (by intro k; fin_cases k <;> rfl)

variable (hw : cechDiff sX A.U.open_ p 3 w = 0) (hv : cechDiff sX A.V p 2 v = A.restrict w)

include hw in
theorem cocycle (i j k l r : Label A.U.open_ O) :
    value w ![j,k,l,r] - value w ![i,k,l,r] + value w ![i,j,l,r]
      - value w ![i,j,k,r] + value w ![i,j,k,l] = 0 := by
  rw [← value_diff3, hw, value_zero]

include hw hv in
theorem residue_closed (i : Fin A.U.m) :
    cechDiff sX (A.pieces (A.U.open_ i)) p 2 (A.residue w v i) = 0 := by
  apply value_ext3
  intro O a' b' c' d'
  let j := A.ambient i a'
  let a := A.proj (A.U.open_ i) a'
  let b := A.proj (A.U.open_ i) b'
  let c := A.proj (A.U.open_ i) c'
  let d := A.proj (A.U.open_ i) d'
  change value (cechDiff sX _ p 2 (A.residue w v j.val))
    ![A.down j.property a, A.down j.property b, A.down j.property c, A.down j.property d] = _
  rw [value_diff2, A.residue_value, A.residue_value, A.residue_value, A.residue_value, value_zero]
  have ht : value v ![b,c,d] - value v ![a,c,d] + value v ![a,b,d] - value v ![a,b,c] =
      value w ![A.up a,A.up b,A.up c,A.up d] := by
    rw [← value_diff2, hv, A.restrict_value]
    apply congrArg (value w)
    funext k; fin_cases k <;> rfl
  refine Eq.trans ?_ (A.cocycle w hw j (A.up a) (A.up b) (A.up c) (A.up d))
  rw [← ht]
  abel

variable [X.IsSeparated]

theorem exact_pieces (sX : X ⟶ Spec (CommRingCat.of K))
    (h : IsAffineOpen O) (hO : O ≤ ⨆ a, A.V a) (p : ℕ) :
    CechAugExact sX (A.pieces O) O (fun _ ↦ inf_le_left) p := by
  have hcov : ⨆ a, A.pieces O a = O := by
    apply le_antisymm (iSup_le fun _ ↦ inf_le_left)
    intro x hx
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp (hO hx)
    exact Opens.mem_iSup.mpr ⟨a, hx, ha⟩
  exact cechAugExact_of_affine sX h (A.pieces O) (fun a ↦ h.inf (A.affine a)) hcov p

abbrev Edge (sX : X ⟶ Spec (CommRingCat.of K)) (p : ℕ) :=
  ∀ i, cechObj sX (A.pieces (A.U.open_ i)) p 1

abbrev Vertex (sX : X ⟶ Spec (CommRingCat.of K)) (p : ℕ) :=
  ∀ i j, cechObj sX (A.pieces (A.U.open_ i ⊓ A.U.open_ j)) p 0

def edge (x : A.Edge sX p) (i : Label A.U.open_ O) (a b : Label A.V O) : deRhamSec sX O p :=
  value (x i.val) ![A.down i.property a, A.down i.property b]

def vertex (z : A.Vertex sX p) (i j : Label A.U.open_ O) (a : Label A.V O) :
    deRhamSec sX O p :=
  value (z i.val j.val) ![A.down (le_inf i.property j.property) a]

variable (x : A.Edge sX p)
  (hx : ∀ i, cechDiff sX (A.pieces (A.U.open_ i)) p 1 (x i) = A.residue w v i)

include hx in
omit [X.IsSeparated] in
theorem edge_diff (i : Label A.U.open_ O) (a b c : Label A.V O) :
    A.edge x i b c - A.edge x i a c + A.edge x i a b =
      value v ![a,b,c] - value w ![i,A.up a,A.up b,A.up c] := by
  unfold edge
  rw [← value_diff1, hx i.val, A.residue_value]

def pair (i j : Fin A.U.m) :
    cechObj sX (A.pieces (A.U.open_ i ⊓ A.U.open_ j)) p 1 := fun α ↦
  let u := labels (A.pieces (A.U.open_ i ⊓ A.U.open_ j)) α
  let a := A.proj (A.U.open_ i ⊓ A.U.open_ j) ∘ u
  let h := (u 0).property.trans inf_le_left
  let I := (⟨i, h.trans inf_le_left⟩ : Label A.U.open_ _)
  let J := (⟨j, h.trans inf_le_right⟩ : Label A.U.open_ _)
  A.edge x I (a 0) (a 1) - A.edge x J (a 0) (a 1) + value w ![I,J,A.up (a 0),A.up (a 1)]

omit [X.IsSeparated] in
theorem pair_value (i j : Label A.U.open_ O) (a b : Label A.V O) :
    value (A.pair w x i.val j.val)
      ![A.down (le_inf i.property j.property) a, A.down (le_inf i.property j.property) b] =
      A.edge x i a b - A.edge x j a b + value w ![i,j,A.up a,A.up b] := by
  unfold value
  unfold pair
  rw [map_add, map_sub]
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_
  · exact value_res_eq (x i.val) (β := ![A.down i.property a, A.down i.property b])
      (by intro k; fin_cases k <;> rfl)
  · exact value_res_eq (x j.val) (β := ![A.down j.property a, A.down j.property b])
      (by intro k; fin_cases k <;> rfl)
  · exact value_res_eq w (β := ![i,j,A.up a,A.up b]) (by intro k; fin_cases k <;> rfl)

include hw hx in
omit [X.IsSeparated] in
theorem pair_closed (i j : Fin A.U.m) :
    cechDiff sX (A.pieces (A.U.open_ i ⊓ A.U.open_ j)) p 1 (A.pair w x i j) = 0 := by
  apply value_ext2
  intro O a' b' c'
  let h := a'.property.trans inf_le_left
  let I : Label A.U.open_ O := ⟨i, h.trans inf_le_left⟩
  let J : Label A.U.open_ O := ⟨j, h.trans inf_le_right⟩
  let a := A.proj _ a'
  let b := A.proj _ b'
  let c := A.proj _ c'
  let h' := le_inf I.property J.property
  change value (cechDiff sX _ p 1 (A.pair w x I.val J.val))
    ![A.down h' a, A.down h' b, A.down h' c] = _
  rw [value_diff1, A.pair_value, A.pair_value, A.pair_value, value_zero]
  linear_combination (norm := abel)
    A.edge_diff w v x hx I a b c - A.edge_diff w v x hx J a b c +
    A.cocycle w hw I J (A.up a) (A.up b) (A.up c)

def diagonal (i : Fin A.U.m) :
    cechObj sX (A.pieces (A.U.open_ i ⊓ A.U.open_ i)) p 0 := fun α ↦
  let a := labels (A.pieces (A.U.open_ i ⊓ A.U.open_ i)) α 0
  let I : Label A.U.open_ _ := ⟨i, (a.property.trans inf_le_left).trans inf_le_left⟩
  value w ![I,I,I,A.up (A.proj _ a)]

omit [X.IsSeparated] in
theorem diagonal_value (i : Label A.U.open_ O) (a : Label A.V O) :
    value (A.diagonal w i.val) ![A.down (le_inf i.property i.property) a] =
      value w ![i,i,i,A.up a] := by
  unfold value
  unfold diagonal
  exact value_res_eq w (β := ![i,i,i,A.up a]) (by intro k; fin_cases k <;> rfl)

include hw in
omit [X.IsSeparated] in
theorem diagonal_diff (i : Fin A.U.m) :
    cechDiff sX (A.pieces (A.U.open_ i ⊓ A.U.open_ i)) p 0 (A.diagonal w i) =
      A.pair w x i i := by
  apply value_ext1
  intro O a' b'
  let I : Label A.U.open_ O := ⟨i, (a'.property.trans inf_le_left).trans inf_le_left⟩
  let a := A.proj _ a'
  let b := A.proj _ b'
  let h := le_inf I.property I.property
  change value (cechDiff sX _ p 0 (A.diagonal w I.val)) ![A.down h a, A.down h b] =
    value (A.pair w x I.val I.val) ![A.down h a, A.down h b]
  rw [value_diff0, A.diagonal_value, A.diagonal_value, A.pair_value]
  linear_combination (norm := abel) -A.cocycle w hw I I I (A.up a) (A.up b)

variable (hs : A.Separating)

include hw hx hs in
theorem exists_vertex :
    ∃ z : A.Vertex sX p, (∀ i j, cechDiff sX (A.pieces (A.U.open_ i ⊓ A.U.open_ j))
        p 0 (z i j) = A.pair w x i j) ∧ ∀ i, z i i = A.diagonal w i := by
  classical
  have ex (i j : Fin A.U.m) : ∃ u, cechDiff sX (A.pieces (A.U.open_ i ⊓ A.U.open_ j))
      p 0 u = A.pair w x i j := by
    by_cases h : i = j
    · subst j
      exact ⟨_, A.diagonal_diff w hw x i⟩
    exact (A.exact_pieces sX ((A.U.isAffine i).inf (A.U.isAffine j)) (hs i j h) p).exactSucc
      0 _ (A.pair_closed w v hw x hx i j)
  choose u hu using ex
  refine ⟨fun i j ↦ if h : i = j then h ▸ A.diagonal w i else u i j, ?_, ?_⟩
  · intro i j
    by_cases h : i = j
    · subst j
      simpa only [dite_true] using A.diagonal_diff w hw x i
    · simpa only [dite_eq_right h] using hu i j
  · intro i
    simp only [dite_true]

variable (z : A.Vertex sX p)
  (hz : ∀ i j, cechDiff sX (A.pieces (A.U.open_ i ⊓ A.U.open_ j)) p 0 (z i j) =
    A.pair w x i j)
  (hz' : ∀ i, z i i = A.diagonal w i)

include hz in
omit [X.IsSeparated] in
theorem vertex_diff (i j : Label A.U.open_ O) (a b : Label A.V O) :
    A.vertex z i j b - A.vertex z i j a =
      A.edge x i a b - A.edge x j a b + value w ![i,j,A.up a,A.up b] := by
  unfold vertex
  rw [← value_diff0, hz i.val j.val, A.pair_value]

def face {q : ℕ} {α : Fin (q + 1) → Fin A.U.m} (h : O ≤ A.U.inter α)
    (k : Fin (q + 1)) : Label A.U.open_ O := ⟨α k, h.trans (opensInter_le _ α k)⟩

def triangle (α : Fin 3 → Fin A.U.m) :
    cechObj sX (A.pieces (A.U.inter α)) p 0 := fun β ↦
  let a := labels (A.pieces (A.U.inter α)) β 0
  let i := A.face (α := α) (a.property.trans inf_le_left)
  let b := A.proj _ a
  A.vertex z (i 1) (i 2) b - A.vertex z (i 0) (i 2) b + A.vertex z (i 0) (i 1) b -
    value w ![i 0,i 1,i 2,A.up b]

omit [X.IsSeparated] in
theorem triangle_value {α : Fin 3 → Fin A.U.m} (h : O ≤ A.U.inter α) (a : Label A.V O) :
    value (A.triangle w z α) ![A.down h a] =
      A.vertex z (A.face h 1) (A.face h 2) a - A.vertex z (A.face h 0) (A.face h 2) a +
        A.vertex z (A.face h 0) (A.face h 1) a -
        value w ![A.face h 0,A.face h 1,A.face h 2,A.up a] := by
  unfold value
  unfold triangle
  rw [map_sub, map_add, map_sub]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_) ?_
  · unfold vertex
    apply value_res_eq
    intro k; fin_cases k; rfl
  · unfold vertex
    apply value_res_eq
    intro k; fin_cases k; rfl
  · unfold vertex
    apply value_res_eq
    intro k; fin_cases k; rfl
  · exact value_res_eq w (β := ![A.face h 0,A.face h 1,A.face h 2,A.up a])
      (by intro k; fin_cases k <;> rfl)

include hw hz in
omit [X.IsSeparated] in
theorem triangle_closed (α : Fin 3 → Fin A.U.m) :
    cechDiff sX (A.pieces (A.U.inter α)) p 0 (A.triangle w z α) = 0 := by
  apply value_ext1
  intro O a' b'
  let h : O ≤ A.U.inter α := a'.property.trans inf_le_left
  let a := A.proj _ a'
  let b := A.proj _ b'
  change value (cechDiff sX _ p 0 (A.triangle w z α)) ![A.down h a, A.down h b] = _
  rw [value_diff0, A.triangle_value, A.triangle_value, value_zero]
  let i := A.face h
  linear_combination (norm := abel)
    A.vertex_diff w x z hz (i 1) (i 2) a b - A.vertex_diff w x z hz (i 0) (i 2) a b +
    A.vertex_diff w x z hz (i 0) (i 1) a b +
    A.cocycle w hw (i 0) (i 1) (i 2) (A.up a) (A.up b)

include hz' in
omit [X.IsSeparated] in
theorem triangle_diagonal (i : Fin A.U.m) :
    A.triangle w z (fun _ ↦ i) = 0 := by
  apply value_ext0
  intro O a'
  let α : Fin 3 → Fin A.U.m := fun _ ↦ i
  let h : O ≤ A.U.inter α := a'.property.trans inf_le_left
  let a := A.proj _ a'
  change value (A.triangle w z α) ![A.down h a] = _
  rw [A.triangle_value, value_zero]
  let I := A.face h 0
  change A.vertex z I I a - A.vertex z I I a + A.vertex z I I a - value w ![I,I,I,A.up a] = 0
  rw [sub_self, zero_add, vertex, hz', A.diagonal_value, sub_self]

include hs in
omit [X.IsSeparated] in
theorem off_support {q : ℕ} (α : Fin (q + 1) → Fin A.U.m)
    (h : ¬∀ i, α i = α 0) : A.U.inter α ≤ ⨆ a, A.V a := by
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact (le_inf (opensInter_le _ α i) (opensInter_le _ α 0)).trans (hs _ _ hi)

include hw hs hz hz' in
theorem exists_triangle :
    ∃ d : cechObj sX A.U.open_ p 2, ∀ α : Fin 3 → Fin A.U.m,
      cechAug sX (A.pieces (A.U.inter α)) (A.U.inter α)
        (fun _ ↦ inf_le_left) p (d α) = A.triangle w z α := by
  have ex (α : Fin 3 → Fin A.U.m) : ∃ u, cechAug sX (A.pieces (A.U.inter α)) (A.U.inter α)
      (fun _ ↦ inf_le_left) p u = A.triangle w z α := by
    by_cases h : ∀ i, α i = α 0
    · generalize e : α 0 = i at h
      have he : α = fun _ ↦ i := funext h
      subst α
      exact ⟨0, (map_zero _).trans (A.triangle_diagonal w z hz' _).symm⟩
    exact (A.exact_pieces sX (A.U.inter_isAffine α) (A.off_support hs α h) p).exact0 _
      (A.triangle_closed w hw x z hz α)
  choose d hd using ex
  exact ⟨d, hd⟩

variable (d : cechObj sX A.U.open_ p 2)
  (hd : ∀ α : Fin 3 → Fin A.U.m, cechAug sX (A.pieces (A.U.inter α)) (A.U.inter α)
    (fun _ ↦ inf_le_left) p (d α) = A.triangle w z α)

omit [X.IsSeparated] in
theorem aug_value (h : O ≤ P) (a : Label A.V O) (u : deRhamSec sX P p) :
    value (cechAug sX (A.pieces P) P (fun _ ↦ inf_le_left) p u) ![A.down h a] =
      deRhamSecRes sX h p u :=
  deRhamSecRes_comp_apply sX _ _ p _

include hd in
omit [X.IsSeparated] in
theorem triple_value (i j k : Label A.U.open_ O) (a : Label A.V O) :
    value d ![i,j,k] = A.vertex z j k a - A.vertex z i k a + A.vertex z i j a -
      value w ![i,j,k,A.up a] := by
  let α := Subtype.val ∘ ![i,j,k]
  have h : O ≤ A.U.inter α := le_iInf fun l ↦ (![i,j,k] l).property
  change deRhamSecRes sX h p (d α) = _
  rw [← A.aug_value h a, hd, A.triangle_value]
  rfl

include hw hs hd in
theorem triple_diff : cechDiff sX A.U.open_ p 2 d = w := by
  funext α
  rw [← value_labels (cechDiff sX A.U.open_ p 2 d) α, ← value_labels w α]
  by_cases h : ∀ i, α i = α 0
  · let i := labels A.U.open_ α 0
    have he : labels A.U.open_ α = ![i,i,i,i] := by
      funext l
      apply Subtype.ext
      fin_cases l <;> exact h _
    rw [he, value_diff2]
    linear_combination (norm := abel) -A.cocycle w hw i i i i i
  apply (A.exact_pieces sX (A.U.inter_isAffine α) (A.off_support hs α h) p).inj
  apply value_ext0
  intro O a'
  let hO : O ≤ A.U.inter α := a'.property.trans inf_le_left
  let a := A.proj _ a'
  have ha : a' = A.down hO a := rfl
  rw [ha, A.aug_value, A.aug_value, value_res, value_res]
  let i := A.face hO
  have he : smaller hO ∘ labels A.U.open_ α = ![i 0,i 1,i 2,i 3] := by
    funext l; fin_cases l <;> rfl
  rw [he, value_diff2, A.triple_value w z d hd _ _ _ a, A.triple_value w z d hd _ _ _ a,
    A.triple_value w z d hd _ _ _ a, A.triple_value w z d hd _ _ _ a]
  linear_combination (norm := abel) -A.cocycle w hw (i 0) (i 1) (i 2) (i 3) (A.up a)

/-- The degenerate terms correct the ordered Čech diagonal. -/
def correction : cechObj sX A.V p 1 := fun α ↦
  let a := labels A.V α
  let i := A.up (a 0)
  let j := A.up (a 1)
  A.vertex z i j (a 1) - A.edge x i (a 0) (a 1) + value w ![i,i,i,j] + value w ![i,j,j,j]

omit [X.IsSeparated] in
theorem correction_value (a b : Label A.V O) :
    value (A.correction w x z) ![a,b] =
      A.vertex z (A.up a) (A.up b) b - A.edge x (A.up a) a b +
        value w ![A.up a,A.up a,A.up a,A.up b] + value w ![A.up a,A.up b,A.up b,A.up b] := by
  unfold value
  unfold correction
  rw [map_add, map_add, map_sub]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_) ?_
  · unfold vertex
    apply value_res_eq
    intro k; fin_cases k; rfl
  · unfold edge
    apply value_res_eq
    intro k; fin_cases k <;> rfl
  · exact value_res_eq w (β := ![A.up a,A.up a,A.up a,A.up b])
      (by intro k; fin_cases k <;> rfl)
  · exact value_res_eq w (β := ![A.up a,A.up b,A.up b,A.up b])
      (by intro k; fin_cases k <;> rfl)

include hw in
omit [X.IsSeparated] in
theorem degeneracies (i j k : Label A.U.open_ O) :
    value w ![i,j,k,k] - value w ![i,j,j,k] + value w ![i,i,j,k] +
      (value w ![j,j,j,k] + value w ![j,k,k,k]) -
      (value w ![i,i,i,k] + value w ![i,k,k,k]) +
      (value w ![i,i,i,j] + value w ![i,j,j,j]) = 0 := by
  linear_combination (norm := abel)
    A.cocycle w hw i j k k k + A.cocycle w hw i j j j k + A.cocycle w hw i i i j k

include hw hx hz hd in
omit [X.IsSeparated] in
theorem correction_diff :
    A.restrict d - cechDiff sX A.V p 1 (A.correction w x z) = v := by
  apply value_ext2
  intro O a b c
  rw [value_sub, value_diff1, A.correction_value, A.correction_value, A.correction_value,
    A.restrict_value]
  have he : A.up ∘ ![a,b,c] = ![A.up a,A.up b,A.up c] := by funext i; fin_cases i <;> rfl
  rw [he, A.triple_value w z d hd _ _ _ c]
  linear_combination (norm := abel)
    A.vertex_diff w x z hz (A.up a) (A.up b) b c + A.edge_diff w v x hx (A.up a) a b c -
    A.degeneracies w hw (A.up a) (A.up b) (A.up c)

include hw hs in
/-- Local primitives on the separated charts give a global boundary in
the homotopy fiber of the restriction to the complement. -/
theorem exact_of_residue
    (h : ∀ i, ∃ u, cechDiff sX (A.pieces (A.U.open_ i)) p 1 u = A.residue w v i) :
    ∃ d : cechObj sX A.U.open_ p 2, ∃ e : cechObj sX A.V p 1,
      cechDiff sX A.U.open_ p 2 d = w ∧ A.restrict d - cechDiff sX A.V p 1 e = v := by
  choose x hx using h
  obtain ⟨z, hz, hz'⟩ := A.exists_vertex w v hw x hx hs
  obtain ⟨d, hd⟩ := A.exists_triangle w hw x hs z hz hz'
  exact ⟨d, A.correction w x z, A.triple_diff w hw hs z d hd,
    A.correction_diff w v hw x hx z hz d hd⟩

end Charts
end CycleQ2IncidencePointSupport

#print axioms CycleQ2IncidencePointSupport.Charts.exact_of_residue
#print axioms CycleQ2IncidencePointSupport.Charts.residue_closed
end

end
