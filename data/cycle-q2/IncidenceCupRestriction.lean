import Proposal.IncidenceAtlasTransition
import HodgeComputer.Constructions.CechDeRham.CurveTrace
import Proposal.IncidenceAtlasExtension

/-!
# Conormal factorization for the two equations of the incidence atlas

Modulo the two equations, wedging with both conormals kills the kernel
of the cotangent map in either argument. The resulting alternating map
therefore factors through two-forms on the closed subscheme.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidenceSupported

open Module HodgeComputer.CechDeRham KaehlerDifferential
open scoped TensorProduct

universe u
variable {A S : Type u} [CommRing A] [CommRing S]

section Descent

variable [Algebra A S]
  {M N Q : Type u} [AddCommGroup M] [AddCommGroup N] [AddCommGroup Q]
  [Module A M] [Module A N] [Module A Q] [Module S N] [Module S Q]
  [IsScalarTower A S N] [IsScalarTower A S Q]

/-- An alternating pair that kills a surjection kernel in each argument
descends to the quotient, including the quotient scalar action. -/
theorem descendAlternatingPair (hs : Function.Surjective (algebraMap A S))
    (p : M →ₗ[A] N) (hp : Function.Surjective p)
    (F : M [⋀^Fin 2]→ₗ[A] Q) (hF : ∀ (v : Fin 2 → M) i, p (v i) = 0 → F v = 0) :
    ∃ G : N [⋀^Fin 2]→ₗ[S] Q, ∀ v, G (p ∘ v) = F v := by
  obtain ⟨s, hs'⟩ := Classical.axiomOfChoice hp
  have eq (v : Fin 2 → M) (i : Fin 2) (x : M) (h : p x = p (v i)) :
      F (Function.update v i x) = F v := by
    have e := hF (Function.update v i (x - v i)) i (by simp [h])
    rwa [AlternatingMap.map_update_sub, Function.update_eq_self, sub_eq_zero] at e
  have same (v w : Fin 2 → M) (h : ∀ i, p (v i) = p (w i)) : F v = F w := by
    let b := Function.update w 0 (v 0)
    have e : Function.update b 1 (v 1) = v := by funext i; fin_cases i <;> simp [b]
    exact (congrArg F e.symm).trans ((eq b 1 (v 1) (by simpa [b] using h 1)).trans
      (eq w 0 (v 0) (h 0)))
  have upd [DecidableEq (Fin 2)] (v : Fin 2 → N) (i : Fin 2) (x : M) :
      F (s ∘ Function.update v i (p x)) = F (Function.update (s ∘ v) i x) := by
    apply same
    intro j
    by_cases h : j = i <;> simp [h, hs']
  refine ⟨{ toFun := fun v ↦ F (s ∘ v)
            map_update_add' := ?_
            map_update_smul' := ?_
            map_eq_zero_of_eq' := ?_ }, fun v ↦ same _ _ (fun i ↦ hs' _)⟩
  · intro _ v i x y
    obtain ⟨a, rfl⟩ := hp x
    obtain ⟨b, rfl⟩ := hp y
    rw [← map_add, upd, upd, upd, AlternatingMap.map_update_add]
  · intro _ v i c x
    obtain ⟨a, rfl⟩ := hs c
    obtain ⟨b, rfl⟩ := hp x
    rw [algebraMap_smul, ← map_smul, upd, upd, AlternatingMap.map_update_smul,
      RingHom.id_apply, algebraMap_smul]
  · intro v i j he hij
    exact F.map_eq_zero_of_eq _ (congrArg s he) hij

end Descent

variable (K : Type u) [CommRing K] [Algebra K A]

omit [CommRing A] in
private theorem range_pair (t : Fin 2 → A) : Set.range t = {t 0, t 1} := by
  ext x
  simp [Set.mem_range, Fin.exists_fin_two, eq_comm]

section Cotangent

variable [Algebra K S] [Algebra A S] [IsScalarTower K A S]
  {Q : Type u} [AddCommGroup Q] [Module A Q] [Module S Q] [IsScalarTower A S Q]

private theorem kill_ker (t : Fin 2 → A)
    (hker : RingHom.ker (algebraMap A S) = Ideal.span (Set.range t))
    (hs : Function.Surjective (algebraMap A S))
    (F : Ω[A⁄K] →ₗ[A] Q) (hF : ∀ i, F (D K A (t i)) = 0)
    (x : Ω[A⁄K]) (hx : KaehlerDifferential.map K K A S x = 0) : F x = 0 := by
  obtain ⟨y, hy⟩ := (exact_kerCotangentToTensor_mapBaseChange K A S hs
    ((1 : S) ⊗ₜ[A] x)).mp (by rw [mapBaseChange_tmul, hx, smul_zero])
  obtain ⟨u, rfl⟩ := Ideal.toCotangent_surjective _ y
  rw [kerCotangentToTensor_toCotangent] at hy
  let b := TensorProduct.isBaseChange A Ω[A⁄K] S
  have e : F (D K A u.val) = F x := by
    rw [← b.lift_eq F, ← b.lift_eq F x]
    exact congrArg (b.lift F) hy
  have ht (i : Fin 2) (q : Q) : t i • q = 0 := by
    have h : t i ∈ RingHom.ker (algebraMap A S) := by
      rw [hker]; exact Ideal.subset_span (Set.mem_range_self i)
    rw [← algebraMap_smul S, RingHom.mem_ker.mp h, zero_smul]
  have hu : u.val ∈ Ideal.span (Set.range t) := hker.le u.prop
  rw [range_pair, Ideal.mem_span_pair] at hu
  obtain ⟨a, b, hab⟩ := hu
  rw [← e, ← hab, map_add, Derivation.leibniz, Derivation.leibniz]
  simp only [map_add, map_smul, ht, hF, smul_zero, add_zero]

private theorem wedge_gen (t : Fin 2 → A) (v : Fin 2 → Ω[A⁄K]) :
    deRhamWedge K A 2 2 (numerator K t) (exteriorPower.ιMulti A 2 v) =
      exteriorPower.ιMulti A 4 (Matrix.vecCons (D K A (t 0)) (Matrix.vecCons (D K A (t 1)) v)) := by
  apply Subtype.ext
  change ExteriorAlgebra.ιMulti A 2 ![D K A (t 0), D K A (t 1)] *
    ExteriorAlgebra.ιMulti A 2 v = ExteriorAlgebra.ιMulti A 4 _
  simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
    mul_one, mul_assoc]
  rfl

private theorem wedge_slot (t : Fin 2 → A) (v : Fin 2 → Ω[A⁄K]) (i j : Fin 2) :
    deRhamWedge K A 2 2 (numerator K t)
      (exteriorPower.ιMulti A 2 (Function.update v i (D K A (t j)))) = 0 := by
  rw [wedge_gen]
  apply (exteriorPower.ιMulti A 4).map_eq_zero_of_eq _ (i := i.succ.succ) (j := j.castSucc.castSucc)
  · rw [Matrix.cons_val_succ, Matrix.cons_val_succ, Function.update_self]
    fin_cases j <;> rfl
  · fin_cases i <;> fin_cases j <;> decide

private theorem map_gen (v : Fin 2 → Ω[A⁄K]) :
    deRhamMapA K A S 2 (exteriorPower.ιMulti A 2 v) =
      exteriorPower.ιMulti S 2 (KaehlerDifferential.map K K A S ∘ v) := by
  have hm (x : Ω[A⁄K]) : kaehlerMap (IsScalarTower.toAlgHom K A S) x =
      KaehlerDifferential.map K K A S x := by
    have hx : x ∈ Submodule.span A (Set.range (D K A)) := by
      rw [span_range_derivation]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, rfl⟩
      rw [kaehlerMap_D, map_D]; rfl
    · simp
    · intro a b _ _ ha hb; rw [map_add, map_add, ha, hb]
    · intro a b _ hb; rw [kaehlerMap_smul, map_smul, hb, ← algebraMap_smul S a]; rfl
  apply Subtype.ext
  change deRhamAlgMap (IsScalarTower.toAlgHom K A S) (ExteriorAlgebra.ιMulti A 2 v) =
    ExteriorAlgebra.ιMulti S 2 _
  simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply,
    map_mul, map_one, deRhamAlgMap_ι, hm]
  rfl

private theorem wedge_tensor_zero (t : Fin 2 → A)
    (hker : RingHom.ker (algebraMap A S) = Ideal.span (Set.range t))
    (hs : Function.Surjective (algebraMap A S))
    (z : deRhamModule K A 2) (hz : deRhamMapA K A S 2 z = 0) :
    (1 : S) ⊗ₜ[A] deRhamWedge K A 2 2 (numerator K t) z = 0 := by
  let F := (TensorProduct.mk A S (deRhamModule K A 4) 1).comp
    (deRhamWedge K A 2 2 (numerator K t))
  let G := F.compAlternatingMap (exteriorPower.ιMulti A 2)
  let p := KaehlerDifferential.map K K A S
  have hG (v : Fin 2 → Ω[A⁄K]) (i : Fin 2) (h : p (v i) = 0) : G v = 0 := by
    let L := G.toMultilinearMap.toLinearMap v i
    have hL (j : Fin 2) : L (D K A (t j)) = 0 := by
      change (1 : S) ⊗ₜ[A] deRhamWedge K A 2 2 (numerator K t)
        (exteriorPower.ιMulti A 2 (Function.update v i (D K A (t j)))) = 0
      rw [wedge_slot, TensorProduct.tmul_zero]
    have e := kill_ker K t hker hs L hL (v i) h
    change G (Function.update v i (v i)) = 0 at e
    rwa [Function.update_eq_self] at e
  obtain ⟨H, hH⟩ := descendAlternatingPair hs p (map_surjective_of_surjective K K A S hs) G hG
  let T := (exteriorPower.alternatingMapLinearEquiv H).restrictScalars A
  have eq : F = T.comp (deRhamMapA K A S 2) := by
    apply exteriorPower.linearMap_ext
    refine AlternatingMap.ext fun v ↦ ?_
    change G v = exteriorPower.alternatingMapLinearEquiv H
      (deRhamMapA K A S 2 (exteriorPower.ιMulti A 2 v))
    rw [map_gen, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact (hH v).symm
  change F z = 0
  rw [eq, LinearMap.comp_apply, hz, map_zero]

end Cotangent

/-- A two-form vanishing on the closed chart gives, after wedging with the
ordered conormal pair, a sum of multiples of the two equations. -/
theorem numerator_wedge_of_map_eq_zero [Algebra K S] (φ : A →ₐ[K] S) (t : Fin 2 → A)
    (hker : RingHom.ker φ.toRingHom = Ideal.span (Set.range t)) (hs : Function.Surjective φ)
    (z : deRhamModule K A 2) (hz : deRhamMap φ 2 z = 0) :
    ∃ P Q : deRhamModule K A 4, deRhamWedge K A 2 2 (numerator K t) z = t 0 • P + t 1 • Q := by
  let I := RingHom.ker φ.toRingHom
  let f : S →ₐ[K] (A ⧸ I) := (Ideal.quotientKerAlgEquivOfSurjective hs).symm.toAlgHom
  have he : IsScalarTower.toAlgHom K A (A ⧸ I) = f.comp φ := by
    ext a
    exact (Ideal.quotientKerAlgEquivOfSurjective_symm_apply hs a).symm
  have hz' : deRhamMapA K A (A ⧸ I) 2 z = 0 := by
    rw [deRhamMapA_apply, he, deRhamMap_comp, LinearMap.comp_apply, hz, map_zero]
  have hI : RingHom.ker (algebraMap A (A ⧸ I)) = Ideal.span (Set.range t) :=
    Ideal.mk_ker.trans hker
  have hm : deRhamWedge K A 2 2 (numerator K t) z ∈
      I • (⊤ : Submodule A (deRhamModule K A 4)) := by
    rw [← LinearMap.ker_tensorProductMk, LinearMap.mem_ker]
    exact wedge_tensor_zero K t hI Ideal.Quotient.mk_surjective z hz'
  rw [show I = _ from hker, range_pair, Ideal.span_insert, Submodule.sup_smul,
    Submodule.ideal_span_singleton_smul, Submodule.ideal_span_singleton_smul] at hm
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hm
  obtain ⟨P, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ha
  obtain ⟨Q, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hb
  exact ⟨P, Q, hab.symm⟩

end CycleQ2IncidenceSupported
end

#print axioms CycleQ2IncidenceSupported.numerator_wedge_of_map_eq_zero

/-!
## Lifting a Čech primitive from a closed subscheme

If a Čech one-cocycle on the ambient scheme becomes a coboundary on
the induced affine cover of a closed subscheme, lift the primitive on
each chart. Subtracting its differential gives a representative whose
pullback vanishes on every intersection.
-/

noncomputable section

namespace CycleQ2IncidenceSupported

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham

variable {K : Type} [Field K]

private theorem forms_surjective {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] (f : A →ₐ[K] B) (hf : Function.Surjective f) (p : ℕ) :
    Function.Surjective (deRhamMap f p) := by
  have hΩ : Function.Surjective (kaehlerMap f) := by
    let := f.toRingHom.toAlgebra
    let := IsScalarTower.of_algHom f
    exact KaehlerDifferential.map_surjective_of_surjective K K A B hf
  intro ω
  have hω : ω ∈ Submodule.span B (Set.range (exteriorPower.ιMulti B p)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hω using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    choose w hw using fun i => hΩ (v i)
    refine ⟨exteriorPower.ιMulti A p w, Subtype.ext ?_⟩
    change deRhamAlgMap f (ExteriorAlgebra.ιMulti A p w) = ExteriorAlgebra.ιMulti B p v
    simp only [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn, Function.comp_def,
      deRhamAlgMap_ι, hw]
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | smul b x _ hx =>
    obtain ⟨a, rfl⟩ := hf b
    obtain ⟨y, rfl⟩ := hx
    exact ⟨a • y, deRhamMap_smul f p a y⟩

variable {X Z : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
  {sZ : Z ⟶ Spec (CommRingCat.of K)} {g : Z ⟶ X} [IsClosedImmersion g]
  (hg : g ≫ sX = sZ)

theorem secPullback_surjective {O : X.Opens} (hO : IsAffineOpen O) :
    Function.Surjective (secPullback hg (show g ⁻¹ᵁ O ≤ g ⁻¹ᵁ O from le_rfl)) := by
  change Function.Surjective (g.appLE O (g ⁻¹ᵁ O) le_rfl).hom
  rw [Scheme.Hom.appLE_eq_app]
  exact g.app_surjective O hO

/-- On a subopen of any chart, the two equations generate the entire kernel. -/
theorem Atlas.tuple_kernel (F : Atlas sX) (hg : g ≫ sX = sZ) (hI : g.ker = F.I)
    {i : Fin F.V.m} {O : X.Opens} (hi : O ≤ F.V.open_ i) (hO : IsAffineOpen O) :
    RingHom.ker (secPullback hg (show g ⁻¹ᵁ O ≤ g ⁻¹ᵁ O from le_rfl)).toRingHom =
      Ideal.span (Set.range (F.tuple hi)) := by
  change RingHom.ker (g.appLE O (g ⁻¹ᵁ O) le_rfl).hom = _
  rw [Scheme.Hom.appLE_eq_app, ← g.ker_apply ⟨O, hO⟩, hI]
  exact F.tuple_ideal hi hO

variable (U : FinAffineCover X) (p : ℕ)

private theorem preimage_inter {q : ℕ} (α : Fin (q + 1) → Fin U.m) :
    (U.pullbackOfAffine g (fun i => (U.isAffine i).preimage g)).inter α =
      g ⁻¹ᵁ U.inter α := by
  apply le_antisymm
  · exact opensInter_preimage_le g (fun _ => le_rfl) α
  · exact le_iInf fun i => g.preimage_mono (opensInter_le U.open_ α i)

private theorem pull_surjective {O : X.Opens} (hO : IsAffineOpen O)
    {T : Z.Opens} (he : T = g ⁻¹ᵁ O) (h : T ≤ g ⁻¹ᵁ O) :
    Function.Surjective (deRhamMap (secPullback hg h) p) := by
  subst T
  exact forms_surjective _ (secPullback_surjective hg hO) p

omit [IsClosedImmersion g] in
private theorem pull_zero {O : X.Opens} {T : Z.Opens}
    (he : T = g ⁻¹ᵁ O) (h : T ≤ g ⁻¹ᵁ O) (ω : deRhamSec sX O p)
    (hω : deRhamMap (secPullback hg h) p ω = 0) :
    deRhamMap (secPullback hg (show g ⁻¹ᵁ O ≤ g ⁻¹ᵁ O from le_rfl)) p ω = 0 := by
  subst T
  exact hω

omit [IsClosedImmersion g] in
/-- Pointwise vanishing is preserved by further restriction in the ambient scheme. -/
theorem pull_zero_restrict {O T : X.Opens} (h : T ≤ O) (ω : deRhamSec sX O p)
    (hω : deRhamMap (secPullback hg (show g ⁻¹ᵁ O ≤ g ⁻¹ᵁ O from le_rfl)) p ω = 0) :
    deRhamMap (secPullback hg (show g ⁻¹ᵁ T ≤ g ⁻¹ᵁ T from le_rfl)) p
      (deRhamSecRes sX h p ω) = 0 := by
  rw [← deRhamSecRes_secPullback hg h (g.preimage_mono h) le_rfl le_rfl, hω, map_zero]

local notation "Vg" => FinAffineCover.pullbackOfAffine U g
  (fun i => IsAffineOpen.preimage (FinAffineCover.isAffine U i) g)
/-- The inverse image family indexed by the original ambient chart indices. -/
abbrev inverseOpens (g : Z ⟶ X) (V : FinAffineCover X) : Fin V.m → Z.Opens :=
  fun i => g ⁻¹ᵁ V.open_ i

local notation "Wg" => inverseOpens g U
local notation "P" => cechPullback hg
  (W := FinAffineCover.open_ U) (V := Wg)
  (fun _ => le_rfl) p

/-- A primitive on the closed subscheme lifts chart by chart to the ambient cover. -/
theorem lift_zero_cochain [X.IsSeparated] : Function.Surjective ((P) 0) := by
  intro w
  choose u hu using fun α : Fin 1 → Fin U.m =>
    pull_surjective hg p (U.inter_isAffine α) (preimage_inter (g := g) U α)
      (opensInter_preimage_le g (V := (Wg)) (W := U.open_) (fun _ => le_rfl) α) (w α)
  exact ⟨u, funext hu⟩

omit [IsClosedImmersion g] in
theorem pull_one_closed (z : cechObj sX U.open_ p 1) (hz : cechDiff sX U.open_ p 1 z = 0) :
    cechDiff sZ (Wg) p 1 ((P) 1 z) = 0 := by
  rw [cechDiff_cechPullback, hz, map_zero]

/-- A vanishing coherent class on the closed subscheme makes it possible
to choose an ambient representative vanishing pointwise on that subscheme. -/
theorem exists_lift_of_zero [X.IsSeparated] (z : cechObj sX U.open_ p 1)
    (hz : cechDiff sX U.open_ p 1 z = 0)
    (hzero : (cechFormComplex sZ (Vg) p).mkH 1 _ (pull_one_closed hg U p z hz) = 0) :
    ∃ u : cechObj sX U.open_ p 0, ∀ α : Fin 2 → Fin U.m,
      deRhamMap (secPullback hg (show g ⁻¹ᵁ U.inter α ≤ g ⁻¹ᵁ U.inter α from le_rfl)) p
        ((z - cechDiff sX U.open_ p 0 u) α) = 0 := by
  let C := cechFormComplex sZ (Vg) p
  obtain ⟨w, hw⟩ := (C.mem_boundaries_succ_iff 0 _).mp ((C.mkH_eq_zero_iff _ _ _).mp hzero)
  obtain ⟨u, hu⟩ := lift_zero_cochain hg U p w
  have hp : (P) 1 (z - cechDiff sX U.open_ p 0 u) = 0 := by
    rw [map_sub, ← cechDiff_cechPullback, hu, sub_eq_zero]
    exact hw.symm
  refine ⟨u, fun α => ?_⟩
  exact pull_zero hg p (preimage_inter (g := g) U α)
    (opensInter_preimage_le g (V := (Wg)) (W := U.open_) (fun _ => le_rfl) α)
    _ (congrFun hp α)

#print axioms Atlas.tuple_kernel
#print axioms secPullback_surjective
#print axioms exists_lift_of_zero

end CycleQ2IncidenceSupported
end

/-!
## Factoring the top cup through the surface

The cup of the atlas row with an ambient two-form cocycle is a boundary
whenever the local products with the logarithmic symbol split on each
pair of principal opens. A corrected mixed edge is then independent of
the chosen invertible equations and extends to an ambient Čech primitive.
-/

noncomputable section

namespace CycleQ2IncidenceSupported.Atlas

open CategoryTheory AlgebraicGeometry TopologicalSpace HodgeComputer.CechDeRham

variable {K : Type} [Field K] {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
    (F : Atlas sX) (z : cechObj sX F.V.open_ 2 1)
    {i j k l : Fin F.V.m} {O P : X.Opens}
    (hi : O ≤ F.V.open_ i) (hj : O ≤ F.V.open_ j) (hk : O ≤ F.V.open_ k)

include hi hj in
theorem pair_le : O ≤ F.V.inter ![i,j] :=
  le_iInf fun a ↦ by fin_cases a; exact hi; exact hj

/-- The two-form on the ordered edge, restricted to any smaller open. -/
def pairVal : deRhamSec sX O 2 :=
  deRhamSecRes sX (F.pair_le hi hj) 2 (z ![i,j])

theorem pairVal_res (h : P ≤ O) :
    deRhamSecRes sX h 2 (F.pairVal z hi hj) = F.pairVal z (h.trans hi) (h.trans hj) :=
  deRhamSecRes_comp_apply sX h (F.pair_le hi hj) 2 _

variable [X.IsSeparated]

/-- A local splitting of the logarithmic product on each double
intersection, natural under further restriction. -/
structure FactorData where
  val : ∀ {i j : Fin F.V.m} {O : X.Opens} {a : Fin 2},
    O ≤ F.domain i a → O ≤ F.V.open_ j → deRhamSec sX O 4
  res : ∀ {i j : Fin F.V.m} {O P : X.Opens} {a : Fin 2}
    (ha : O ≤ F.domain i a) (hj : O ≤ F.V.open_ j) (h : P ≤ O),
    deRhamSecRes sX h 4 (val ha hj) = val (h.trans ha) (h.trans hj)
  diff : ∀ {i j : Fin F.V.m} {O : X.Opens} {a b : Fin 2}
    (ha : O ≤ F.domain i a) (hb : O ≤ F.domain i b) (hj : O ≤ F.V.open_ j),
    val hb hj - val ha hj = deRhamWedge K (Sec sX O) 2 2
      (F.edge ha hb) (F.pairVal z (ha.trans (F.domain_le i a)) hj)

omit [X.IsSeparated] in
theorem restrict_pair (α : Fin 2 → Fin F.V.m) (h : O ≤ F.V.inter α) :
    deRhamSecRes sX h 2 (z α) =
      F.pairVal z (h.trans (opensInter_le F.V.open_ α 0))
        (h.trans (opensInter_le F.V.open_ α 1)) := by
  obtain ⟨x, y, rfl⟩ : ∃ x y, α = ![x, y] :=
    ⟨α 0, α 1, by funext n; fin_cases n <;> rfl⟩
  rfl

omit [X.IsSeparated] in
theorem pairVal_add (hz : cechDiff sX F.V.open_ 2 1 z = 0) :
    F.pairVal z hi hj + F.pairVal z hj hk = F.pairVal z hi hk := by
  let α : Fin 3 → Fin F.V.m := ![i,j,k]
  have h : O ≤ F.V.inter α := le_iInf fun n ↦ by
    fin_cases n
    · exact hi
    · exact hj
    · exact hk
  have e := congrArg (deRhamSecRes sX h 2) (congrFun hz α)
  change deRhamSecRes sX h 2 (∑ n : Fin 3, (-1 : ℤ)^n.val • deRhamSecRes sX
    (opensInter_le_face F.V.open_ α n) 2 (z (α ∘ n.succAbove))) = deRhamSecRes sX h 2 0 at e
  rw [map_sum, Fin.sum_univ_three, map_zero] at e
  simp only [map_zsmul, restrict_pair, pairVal_res] at e
  change (1 : ℤ) • F.pairVal z hj hk + (-1 : ℤ) • F.pairVal z hi hk +
    (1 : ℤ) • F.pairVal z hi hj = 0 at e
  rw [one_zsmul, neg_one_zsmul, one_zsmul, add_comm, ← add_assoc,
    ← sub_eq_add_neg, sub_eq_zero] at e
  exact e

variable (H : F.FactorData z) {a b a' b' : Fin 2}
    (ha : O ≤ F.domain i a) (hb : O ≤ F.domain j b)
    (ha' : O ≤ F.domain i a') (hb' : O ≤ F.domain j b')

theorem edge_change :
    F.edge ha' hb' - F.edge ha hb = F.edge hb hb' - F.edge ha ha' := by
  let h := ha.trans (F.domain_le i a)
  let g := hb.trans (F.domain_le j b)
  rw [edge_same F hb hb', edge_same F ha ha']
  exact (F.restricted h g).edge_diff ![a,a'] ![b,b']
    ![inverseChoice sX (t := atlasGenerators sX F.I F.V F.W F.chart i) ha,
      inverseChoice sX (t := atlasGenerators sX F.I F.V F.W F.chart i) ha']
    ![inverseChoice sX (t := atlasGenerators sX F.I F.V F.W F.chart j) hb,
      inverseChoice sX (t := atlasGenerators sX F.I F.V F.W F.chart j) hb']
    (by intro n; fin_cases n
        · exact inverseChoice_val sX (t := atlasGenerators sX F.I F.V F.W F.chart i) ha h
        · exact inverseChoice_val sX (t := atlasGenerators sX F.I F.V F.W F.chart i) ha' h)
    (by intro n; fin_cases n
        · exact inverseChoice_val sX (t := atlasGenerators sX F.I F.V F.W F.chart j) hb g
        · exact inverseChoice_val sX (t := atlasGenerators sX F.I F.V F.W F.chart j) hb' g)

/-- The local primitive is the mixed edge wedged with the two-form on
the back face, minus the Čech differential of the splitting. -/
def corrected : deRhamSec sX O 4 :=
  deRhamWedge K (Sec sX O) 2 2 (F.edge ha hb)
    (F.pairVal z (hb.trans (F.domain_le j b)) hk) -
    H.val hb hk + H.val ha hk - H.val ha (hb.trans (F.domain_le j b))

omit [X.IsSeparated] in
private theorem wedge_res (h : P ≤ O) (x y : deRhamSec sX O 2) :
    deRhamSecRes sX h 4 (deRhamWedge K (Sec sX O) 2 2 x y) =
      deRhamWedge K (Sec sX P) 2 2 (deRhamSecRes sX h 2 x) (deRhamSecRes sX h 2 y) :=
  deRhamMap_wedge (secRes sX h) 2 2 x y

theorem corrected_res (h : P ≤ O) :
    deRhamSecRes sX h 4 (F.corrected z hk H ha hb) =
      F.corrected z (h.trans hk) H (h.trans ha) (h.trans hb) := by
  unfold corrected
  rw [map_sub, map_add, map_sub, H.res, H.res, H.res]
  rw [wedge_res, edge_res, pairVal_res]

private theorem independence {A M N : Type} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (B : M →ₗ[A] M →ₗ[A] N)
    (x y z e e' r s : M) (a b c a' b' c' : N) (h : x + y = z)
    (he : e' - e = s - r) (ha : a' - a = B s y) (hb : b' - b = B r z)
    (hc : c' - c = B r x) :
    B e' y - a' + b' - c' = B e y - a + b - c := by
  rw [sub_eq_iff_eq_add.mp he, sub_eq_iff_eq_add.mp ha,
    sub_eq_iff_eq_add.mp hb, sub_eq_iff_eq_add.mp hc, ← h,
    map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, map_add]
  abel

theorem corrected_independent (hz : cechDiff sX F.V.open_ 2 1 z = 0) :
    F.corrected z hk H ha' hb' = F.corrected z hk H ha hb :=
  independence (deRhamWedge K (Sec sX O) 2 2) _ _ _ _ _ _ _ _ _ _ _ _ _
    (F.pairVal_add z (ha.trans (F.domain_le i a)) (hb.trans (F.domain_le j b)) hk hz)
    (F.edge_change ha hb ha' hb') (H.diff hb hb' hk) (H.diff ha ha' hk)
    (H.diff ha ha' (hb.trans (F.domain_le j b)))

variable [CharZero K] [IsLocallyNoetherian X]

/-- A form on the simultaneous principal subdivision of a punctured
intersection extends if the restrictions agree for all choices of pieces. -/
theorem extend_local {q : ℕ} (α : Fin (q + 1) → Fin F.V.m) (p : ℕ)
    (f : ∀ (P : X.Opens), P ≤ F.V.inter α → ∀ β : Fin (q + 1) → Fin 2,
      (∀ n, P ≤ F.domain (α n) (β n)) → deRhamSec sX P p)
    (hf : ∀ (O P : X.Opens) (hO : O ≤ F.V.inter α) (h : P ≤ O)
      (β γ : Fin (q + 1) → Fin 2) (hβ : ∀ n, O ≤ F.domain (α n) (β n))
      (hγ : ∀ n, P ≤ F.domain (α n) (γ n)),
      deRhamSecRes sX h p (f O hO β hβ) = f P (h.trans hO) γ hγ) :
    ∃! x : deRhamSec sX (F.V.inter α) p, ∀ (P : X.Opens) (hp : P ≤ F.V.inter α)
      (β : Fin (q + 1) → Fin 2) (hβ : ∀ n, P ≤ F.domain (α n) (β n)),
      deRhamSecRes sX hp p x = f P hp β hβ := by
  let e := (Fintype.equivFin (Fin (q + 1) → Fin 2)).symm
  let A := fun k ↦ ⨅ n, F.domain (α n) (e k n)
  have ha : ∀ k, IsAffineOpen (A k) := fun _ ↦
    IsAffineOpen.iInf fun n ↦ (F.V.isAffine (α n)).basicOpen _
  have hb : ∀ k n, A k ≤ F.domain (α n) (e k n) := fun k n ↦ iInf_le _ n
  have hU : ∀ k, A k ≤ F.V.inter α := fun k ↦
    le_iInf fun n ↦ (hb k n).trans (F.domain_le _ _)
  have hc : ⨆ k, A k = F.W ⊓ F.V.inter α := by
    have cov (i) : F.W ⊓ F.V.open_ i = ⨆ a, F.domain i a :=
      atlasGenerators_complement sX F.I F.V F.W F.chart F.complement i
    refine le_antisymm (iSup_le fun k ↦ le_inf ?_ (hU k)) ?_
    · exact (hb k 0).trans ((le_iSup (F.domain (α 0)) _).trans ((cov _).ge.trans inf_le_left))
    intro z hz
    have h' : ∀ n, ∃ a, z ∈ F.domain (α n) a := by
      intro n
      apply Opens.mem_iSup.mp
      rw [← cov]
      exact ⟨hz.1, opensInter_le _ α n hz.2⟩
    choose f hf using h'
    obtain ⟨k, rfl⟩ := e.surjective f
    exact Opens.mem_iSup.mpr ⟨k, (mem_opensInter (fun n ↦ F.domain (α n) (e k n)) id z).mpr hf⟩
  have he := atlas_extends sX (F.V.inter_isAffine α) A ha p F.I F.W F.complement
    (opensInter_le _ α 0) (F.chart _) hc hU
  obtain ⟨x, hx, hu⟩ := he (fun k ↦ f (A k) (hU k) (e k) (hb k))
    (by
      intro i j P hi hj
      have h' : ∀ n, P ≤ F.domain (α n) (e i n) := fun n ↦ hi.trans (hb i n)
      exact (hf _ _ _ hi _ _ (hb i) h').trans (hf _ _ _ hj _ _ (hb j) h').symm)
  refine ⟨x, ?_, fun y hy ↦ hu y (fun k ↦ hy _ _ _ (hb k))⟩
  intro P hp β hβ
  obtain ⟨k, rfl⟩ := e.surjective β
  have h : P ≤ A k := le_iInf hβ
  have eq := congrArg (deRhamSecRes sX h p) (hx k)
  rw [deRhamSecRes_comp_apply] at eq
  exact eq.trans (hf _ _ _ h _ _ (hb k) hβ)

variable (hz : cechDiff sX F.V.open_ 2 1 z = 0)

include H hz in
private theorem exists_corrected (α : Fin 3 → Fin F.V.m) :
    ∃! x : deRhamSec sX (F.V.inter α) 4, ∀ (P : X.Opens) (hp : P ≤ F.V.inter α)
      (β : Fin 3 → Fin 2) (hβ : ∀ n, P ≤ F.domain (α n) (β n)),
      deRhamSecRes sX hp 4 x = F.corrected z
        (hp.trans (opensInter_le F.V.open_ α 2)) H (hβ 0) (hβ 1) := by
  refine F.extend_local α 4 (fun P hp _ hβ ↦ F.corrected z
    (hp.trans (opensInter_le F.V.open_ α 2)) H (hβ 0) (hβ 1)) ?_
  intro O P hO h β γ hβ hγ
  rw [corrected_res]
  exact F.corrected_independent z _ H _ _ _ _ hz

/-- The regular correction on the ambient triple intersections. -/
def primitiveOfFactor : cechObj sX F.V.open_ 4 2 :=
  fun α ↦ (F.exists_corrected z H hz α).exists.choose

theorem primitiveOfFactor_res (α : Fin 3 → Fin F.V.m)
    (h : O ≤ F.V.inter α) (β : Fin 3 → Fin 2)
    (hβ : ∀ n, O ≤ F.domain (α n) (β n)) :
    deRhamSecRes sX h 4 (F.primitiveOfFactor z H hz α) =
      F.corrected z (h.trans (opensInter_le F.V.open_ α 2)) H (hβ 0) (hβ 1) :=
  (F.exists_corrected z H hz α).exists.choose_spec _ h β hβ

private theorem correction_boundary {A M N : Type} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    (B : M →ₗ[A] M →ₗ[A] N) (e₀₁ e₀₂ e₁₂ z₁₂ z₁₃ z₂₃ : M)
    (h₀₁ h₀₂ h₀₃ h₁₂ h₁₃ h₂₃ : N) (hz : z₁₂ + z₂₃ = z₁₃) :
    (B e₁₂ z₂₃ - h₂₃ + h₁₃ - h₁₂) -
      (B e₀₂ z₂₃ - h₂₃ + h₀₃ - h₀₂) +
      (B e₀₁ z₁₃ - h₁₃ + h₀₃ - h₀₁) -
      (B e₀₁ z₁₂ - h₁₂ + h₀₂ - h₀₁) =
      B (e₁₂ - e₀₂ + e₀₁) z₂₃ := by
  rw [← hz, map_add, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  abel

private theorem restrict_cup (α : Fin 4 → Fin F.V.m) (hp : O ≤ F.V.inter α)
    (β : Fin 4 → Fin 2) (hβ : ∀ n, O ≤ F.domain (α n) (β n)) :
    deRhamSecRes sX hp 4 (cechCupTerm sX F.V 2 2 2 1 F.twoForms z α) =
      deRhamWedge K (Sec sX O) 2 2
        (F.edge (hβ 1) (hβ 2) - F.edge (hβ 0) (hβ 2) + F.edge (hβ 0) (hβ 1))
        (F.pairVal z (hp.trans (opensInter_le F.V.open_ α 2))
          (hp.trans (opensInter_le F.V.open_ α 3))) := by
  unfold cechCupTerm
  rw [show (-1 : ℤ) ^ (2 * 2) = 1 by decide, one_zsmul]
  rw [wedge_res, deRhamSecRes_comp_apply, deRhamSecRes_comp_apply,
    F.resTwo (α ∘ awFront 2 1) _ (hβ 0) (hβ 1) (hβ 2), F.restrict_pair]
  rfl

/-- The ambient primitive has precisely the normalized top cup as its
Čech boundary. All six terms from the splittings cancel on the quadruple
intersection. -/
theorem primitiveOfFactor_diff :
    cechDiff sX F.V.open_ 4 2 (F.primitiveOfFactor z H hz) =
      cechCupTerm sX F.V 2 2 2 1 F.twoForms z := by
  funext α
  apply F.check_local α 4
  intro P hp β hβ
  rw [F.restrict_cup z α hp β hβ]
  change deRhamSecRes sX hp 4 (∑ n : Fin 4, (-1 : ℤ)^n.val • deRhamSecRes sX
    (opensInter_le_face F.V.open_ α n) 4 (F.primitiveOfFactor z H hz (α ∘ n.succAbove))) = _
  rw [map_sum, Fin.sum_univ_four]
  simp only [map_zsmul, deRhamSecRes_comp_apply]
  have face (n : Fin 4) (h : P ≤ F.V.inter (α ∘ n.succAbove)) :
      deRhamSecRes sX h 4 (F.primitiveOfFactor z H hz (α ∘ n.succAbove)) =
        F.corrected z (hp.trans (opensInter_le F.V.open_ α (n.succAbove 2))) H
          (hβ (n.succAbove 0)) (hβ (n.succAbove 1)) :=
    F.primitiveOfFactor_res z H hz _ h (β ∘ n.succAbove) (fun j ↦ hβ (n.succAbove j))
  rw [face 0, face 1, face 2, face 3]
  change (1 : ℤ) • _ + (-1 : ℤ) • _ + (1 : ℤ) • _ + (-1 : ℤ) • _ = _
  rw [one_zsmul, neg_one_zsmul, one_zsmul, neg_one_zsmul, ← sub_eq_add_neg, ← sub_eq_add_neg]
  let h (n : Fin 4) := hp.trans (opensInter_le F.V.open_ α n)
  exact correction_boundary (deRhamWedge K (Sec sX P) 2 2)
    (F.edge (hβ 0) (hβ 1)) (F.edge (hβ 0) (hβ 2)) (F.edge (hβ 1) (hβ 2))
    (F.pairVal z (h 1) (h 2)) (F.pairVal z (h 1) (h 3)) (F.pairVal z (h 2) (h 3))
    (H.val (hβ 0) (h 1)) (H.val (hβ 0) (h 2)) (H.val (hβ 0) (h 3))
    (H.val (hβ 1) (h 2)) (H.val (hβ 1) (h 3)) (H.val (hβ 2) (h 3))
    (F.pairVal_add z (h 1) (h 2) (h 3) hz)

theorem cup_boundary (hz : cechDiff sX F.V.open_ 2 1 z = 0) (H : F.FactorData z) :
    ∃ b : cechObj sX F.V.open_ 4 2,
      cechDiff sX F.V.open_ 4 2 b = cechCupTerm sX F.V 2 2 2 1 F.twoForms z :=
  ⟨F.primitiveOfFactor z H hz, F.primitiveOfFactor_diff z H hz⟩

end CycleQ2IncidenceSupported.Atlas
end

#print axioms CycleQ2IncidenceSupported.Atlas.cup_boundary

/-!
## A primitive for the local symbol paired with a two-form

When the conormal numerator wedged with the two-form is in the ideal
of the incidence locus, write the resulting top form as `f • P + g • Q`.
On the two principal opens the sections `-Q / f` and `P / g` give a
primitive of the ordered logarithmic edge wedged with the two-form.
-/

noncomputable section

namespace CycleQ2IncidenceSupported.Atlas

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham

variable {K : Type} [Field K]

section Algebra

variable {A : Type} [CommRing A] [Algebra K A] {B : Type} [CommRing B] [Algebra K B]

private def topCorrection (P Q : deRhamModule K A 4) (x : Fin 2 → A) : deRhamModule K A 4 :=
  x 1 • P - x 0 • Q

private theorem topCorrection_diff {t x y : Fin 2 → A} (hx : Splits t x) (hy : Splits t y)
    (P Q : deRhamModule K A 4) :
    topCorrection P Q y - topCorrection P Q x = area x y • (t 0 • P + t 1 • Q) := by
  unfold Splits at hx hy
  have h₀ : area x y * t 0 = y 1 - x 1 := by
    unfold area
    linear_combination y 1 * hx - x 1 * hy
  have h₁ : area x y * t 1 = x 0 - y 0 := by
    unfold area
    linear_combination x 0 * hy - y 0 * hx
  rw [smul_add, smul_smul, smul_smul, h₀, h₁]
  unfold topCorrection
  module

private theorem topCorrection_map (f : A →ₐ[K] B) (P Q : deRhamModule K A 4)
    (a : Fin 2) (x : Aˣ) :
    deRhamMap f 4 (topCorrection P Q (principal a x)) =
      topCorrection (deRhamMap f 4 P) (deRhamMap f 4 Q)
        (principal a (Units.map f.toMonoidHom x)) := by
  rw [← map_principal]
  simp only [topCorrection, Function.comp_apply, map_sub, deRhamMap_smul]

private theorem topCorrection_symbol {t : Fin 2 → A} {a b : Fin 2} {x y : Aˣ}
    (hx : (x : A) = t a) (hy : (y : A) = t b)
    {P Q : deRhamModule K A 4} {α : deRhamModule K A 2}
    (h : deRhamWedge K A 2 2 (numerator K t) α = t 0 • P + t 1 • Q) :
    topCorrection P Q (principal b y) - topCorrection P Q (principal a x) =
      deRhamWedge K A 2 2 (regularImmersionTheta (K := K) ![x, y]) α := by
  rw [topCorrection_diff (principal_splits hx) (principal_splits hy), ← h,
    principal_log t ![a, b] ![x, y] (by intro k; fin_cases k; exact hx; exact hy)]
  exact (LinearMap.congr_fun (map_smul (deRhamWedge K A 2 2) _ _) α).symm

private theorem numerator_res (f : A →ₐ[K] B) {t : Fin 2 → A}
    {P Q : deRhamModule K A 4} {α : deRhamModule K A 2}
    (h : deRhamWedge K A 2 2 (numerator K t) α = t 0 • P + t 1 • Q) :
    deRhamWedge K B 2 2 (numerator K (f ∘ t)) (deRhamMap f 2 α) =
      f (t 0) • deRhamMap f 4 P + f (t 1) • deRhamMap f 4 Q := by
  rw [← numerator_map, ← deRhamMap_wedge, h, map_add, deRhamMap_smul, deRhamMap_smul]

end Algebra

variable {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)} (F : Atlas sX)
    {i j : Fin F.V.m} {O : X.Opens} {a b : Fin 2}
    (P Q : deRhamSec sX (F.V.inter ![i,j]) 4)
    (ha : O ≤ F.domain i a) (hb : O ≤ F.domain i b) (hj : O ≤ F.V.open_ j)

local notation "G" => atlasGenerators sX F.I F.V F.W F.chart i

/-- The two local top forms associated to a fixed ideal decomposition on a double overlap. -/
def factorVertex : deRhamSec sX O 4 :=
  let h := F.pair_le (ha.trans (F.domain_le i a)) hj
  topCorrection (deRhamSecRes sX h 4 P) (deRhamSecRes sX h 4 Q)
    (principal a (inverseChoice sX (t := G) ha))

theorem factorVertex_res {R : X.Opens} (h : R ≤ O) :
    deRhamSecRes sX h 4 (F.factorVertex P Q ha hj) =
      F.factorVertex P Q (h.trans ha) (h.trans hj) := by
  unfold factorVertex
  erw [show deRhamSecRes sX h 4 = deRhamMap (secRes sX h) 4 from rfl,
    topCorrection_map, inverseChoice_res sX (t := G) ha h]
  rw [← show deRhamSecRes sX h 4 = deRhamMap (secRes sX h) 4 from rfl,
    deRhamSecRes_comp_apply, deRhamSecRes_comp_apply]

variable [X.IsSeparated] (z : cechObj sX F.V.open_ 2 1)

local notation "T" => F.tuple (opensInter_le F.V.open_ ![i,j] 0)

theorem factorVertex_diff
    (hn : deRhamWedge K _ 2 2 (numerator K (T)) (z ![i,j]) = (T) 0 • P + (T) 1 • Q) :
    F.factorVertex P Q hb hj - F.factorVertex P Q ha hj =
      deRhamWedge K (Sec sX O) 2 2 (F.edge ha hb)
        (F.pairVal z (ha.trans (F.domain_le i a)) hj) := by
  let hi := ha.trans (F.domain_le i a)
  let h := F.pair_le hi hj
  have e := numerator_res (secRes sX h) hn
  have e' : deRhamWedge K _ 2 2 (numerator K (F.tuple hi)) (F.pairVal z hi hj) =
      F.tuple hi 0 • deRhamSecRes sX h 4 P + F.tuple hi 1 • deRhamSecRes sX h 4 Q := by
    have hr : secRes sX h ∘ (T) = F.tuple hi := F.tuple_res (opensInter_le F.V.open_ ![i,j] 0) h
    rw [← hr]
    exact e
  rw [F.edge_same]
  exact topCorrection_symbol (t := F.tuple hi)
    (inverseChoice_val sX (t := G) ha hi) (inverseChoice_val sX (t := G) hb hi) e'

/-- A decomposition on each double overlap gives a compatible splitting of
the logarithmic cup product, with no compatibility assumed between decompositions. -/
def factorData_of_numerator
    (hn : ∀ i j : Fin F.V.m, ∃ P Q : deRhamSec sX (F.V.inter ![i,j]) 4,
      deRhamWedge K _ 2 2 (numerator K (F.tuple (opensInter_le F.V.open_ ![i,j] 0))) (z ![i,j]) =
        F.tuple (opensInter_le F.V.open_ ![i,j] 0) 0 • P +
        F.tuple (opensInter_le F.V.open_ ![i,j] 0) 1 • Q) :
    F.FactorData z := by
  choose P Q h using hn
  exact {
    val := fun {i j} _ _ ha hj ↦ F.factorVertex (P i j) (Q i j) ha hj
    res := fun {i j} _ _ _ ha hj e ↦ F.factorVertex_res (P i j) (Q i j) ha hj e
    diff := fun {i j} _ _ _ ha hb hj ↦ F.factorVertex_diff (P i j) (Q i j) ha hb hj z (h i j) }

end CycleQ2IncidenceSupported.Atlas
end

#print axioms CycleQ2IncidenceSupported.Atlas.factorData_of_numerator

/-!
## Dependence of the top cup on the restricted two-form

A primitive on the closed surface can be lifted separately on each
ambient chart. Subtract its differential, apply the conormal computation
on each overlap, and extend the corrected mixed edges. The last step
adds back the cup with the lifted primitive.
-/

noncomputable section

namespace CycleQ2IncidenceSupported.Atlas

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham

variable {K : Type} [Field K] [CharZero K] {X Z : Scheme.{0}}
  [X.IsSeparated] [IsLocallyNoetherian X] {sX : X ⟶ Spec (CommRingCat.of K)}
  (F : Atlas sX)

private theorem cup_sub (x y : cechObj sX F.V.open_ 2 1) :
    cechCupTerm sX F.V 2 2 2 1 F.twoForms (x - y) =
      cechCupTerm sX F.V 2 2 2 1 F.twoForms x - cechCupTerm sX F.V 2 2 2 1 F.twoForms y := by
  funext α
  unfold cechCupTerm
  have h (β) : (x - y) β = x β - y β := rfl
  rw [h, map_sub, map_sub, smul_sub]
  rfl

private theorem cup_add_back (z : cechObj sX F.V.open_ 2 1)
    (u : cechObj sX F.V.open_ 2 0) (b : cechObj sX F.V.open_ 4 2)
    (hb : cechDiff sX F.V.open_ 4 2 b =
      cechCupTerm sX F.V 2 2 2 1 F.twoForms (z - cechDiff sX F.V.open_ 2 0 u)) :
    ∃ w, cechDiff sX F.V.open_ 4 2 w = cechCupTerm sX F.V 2 2 2 1 F.twoForms z := by
  have e := cechDiff_cechCupTerm_of_closed_left sX F.V F.twoForms F.twoForms_closed u
  rw [show (-1 : ℤ) ^ 2 = 1 by decide, one_zsmul] at e
  refine ⟨b + cechCupTerm sX F.V 2 2 2 0 F.twoForms u, ?_⟩
  rw [map_add, hb, F.cup_sub, e, sub_add_cancel]

variable {sZ : Z ⟶ Spec (CommRingCat.of K)} {g : Z ⟶ X}
  [IsClosedImmersion g] (hg : g ≫ sX = sZ) (hI : g.ker = F.I)

local notation "V" => FinAffineCover.pullbackOfAffine F.V g
  (fun i => IsAffineOpen.preimage (FinAffineCover.isAffine F.V i) g)

include hI in
theorem cup_boundary_of_restriction (z : cechObj sX F.V.open_ 2 1)
    (hz : cechDiff sX F.V.open_ 2 1 z = 0)
    (hzero : (cechFormComplex sZ (V) 2).mkH 1 _ (pull_one_closed hg F.V 2 z hz) = 0) :
    ∃ b, cechDiff sX F.V.open_ 4 2 b = cechCupTerm sX F.V 2 2 2 1 F.twoForms z := by
  obtain ⟨u, hu⟩ := exists_lift_of_zero hg F.V 2 z hz hzero
  let z' := z - cechDiff sX F.V.open_ 2 0 u
  have hz' : cechDiff sX F.V.open_ 2 1 z' = 0 := by
    have hdd : cechDiff sX F.V.open_ 2 1 (cechDiff sX F.V.open_ 2 0 u) = 0 :=
      LinearMap.congr_fun (cechDiff_comp_cechDiff sX F.V.open_ 2 0) u
    unfold z'
    rw [map_sub, hz, hdd, sub_zero]
  have hdata : Nonempty (F.FactorData z') := by
    refine ⟨F.factorData_of_numerator z' ?_⟩
    intro i j
    have ha := F.V.inter_isAffine ![i,j]
    exact numerator_wedge_of_map_eq_zero K _ _
      (F.tuple_kernel hg hI (opensInter_le F.V.open_ ![i,j] 0) ha)
      (secPullback_surjective hg ha) _ (hu ![i,j])
  obtain ⟨b, hb⟩ := F.cup_boundary z' hz' hdata.some
  exact F.cup_add_back z u b hb

include hI in
/-- The coherent top row of the normalized cup depends only on the
coherent class of the two-form edge restricted to the closed surface. -/
theorem cup_compare (z z' : cechObj sX F.V.open_ 2 1)
    (hz : cechDiff sX F.V.open_ 2 1 z = 0) (hz' : cechDiff sX F.V.open_ 2 1 z' = 0)
    (he : (cechFormComplex sZ (V) 2).mkH 1 _ (pull_one_closed hg F.V 2 z hz) =
      (cechFormComplex sZ (V) 2).mkH 1 _ (pull_one_closed hg F.V 2 z' hz')) :
    ∃ b, cechDiff sX F.V.open_ 4 2 b =
      cechCupTerm sX F.V 2 2 2 1 F.twoForms z - cechCupTerm sX F.V 2 2 2 1 F.twoForms z' := by
  let C := cechFormComplex sZ (V) 2
  have hsub : cechDiff sX F.V.open_ 2 1 (z - z') = 0 := by rw [map_sub, hz, hz', sub_zero]
  rw [← F.cup_sub]
  apply F.cup_boundary_of_restriction hg hI _ hsub
  apply (C.mkH_eq_zero_iff _ _ _).mpr
  rw [map_sub]
  exact (C.mkH_eq_mkH_iff _ _ _ _ _).mp he

end CycleQ2IncidenceSupported.Atlas
end

#print axioms CycleQ2IncidenceSupported.Atlas.cup_compare
