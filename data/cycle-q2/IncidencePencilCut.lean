import Proposal.IncidencePencilSplit

/-!
# The translated pencil equation and its geometric points

After scalar extension of the overlap to a splitting field, the equation
of a regular value cuts out exactly the product of the residue fields.
This identifies the principal ideal as the intersection of the point
ideals in the overlap ring before passing to any cohomology.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace CycleQ2IncidencePencilSplit

open scoped TensorProduct LaurentPolynomial
open LaurentPolynomial (T)

variable {L B F : Type} [Field L] [CommRing B] [Field F]
  [Algebra L B] [Algebra L F] [Algebra L[T;T⁻¹] B] [IsScalarTower L L[T;T⁻¹] B]

local notation "A" => L[T;T⁻¹]
local notation "R" => F ⊗[L] B

/-- The difference between the pencil coordinate and its prescribed value. -/
def cut (L B : Type) [Field L] [CommRing B] [Algebra L B] [Algebra L F] [Algebra L[T;T⁻¹] B]
    (t : F) : F ⊗[L] B :=
  (1 : F) ⊗ₜ[L] (algebraMap L[T;T⁻¹] B (T 1)) - t ⊗ₜ[L] (1 : B)

private theorem laurent_ext {D : Type} [CommRing D] (f g : L[T;T⁻¹] →+* D)
    (hc : ∀ l : L, f (algebraMap L (A) l) = g (algebraMap L (A) l))
    (ht : f (T 1) = g (T 1)) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial L))
  apply Polynomial.ringHom_ext
  · intro l
    rw [RingHom.comp_apply, RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_C]
    exact hc l
  · rw [RingHom.comp_apply, RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
      Polynomial.toLaurent_X]
    exact ht

section Kernel

variable [Algebra L[T;T⁻¹] F] [IsScalarTower L L[T;T⁻¹] F]

local instance : TensorProduct.CompatibleSMul (A) L F B := TensorProduct.CompatibleSMul.isScalarTower

local notation "π" => Algebra.TensorProduct.mapOfCompatibleSMul (A) L F F B

private theorem restrict_corner (I : Ideal (R)) (ht : cut L B (algebraMap (A) F (T 1)) ∈ I) :
    ∀ a : L[T;T⁻¹], Ideal.Quotient.mk I (1 ⊗ₜ[L] algebraMap (A) B a) =
      Ideal.Quotient.mk I (algebraMap (A) F a ⊗ₜ[L] (1 : B)) := by
  let g : B →ₐ[L] R := Algebra.TensorProduct.includeRight
  let f : F →ₐ[L] R := Algebra.TensorProduct.includeLeft
  let p := Ideal.Quotient.mk I
  let y := p.comp (g.toRingHom.comp (algebraMap (A) B))
  let z := p.comp (f.toRingHom.comp (algebraMap (A) F))
  have h : y = z := by
    apply laurent_ext
    · intro l
      change p (g (algebraMap (A) B (algebraMap L (A) l))) =
        p (f (algebraMap (A) F (algebraMap L (A) l)))
      rw [← IsScalarTower.algebraMap_apply L (A) B,
        ← IsScalarTower.algebraMap_apply L (A) F, g.commutes, f.commutes]
    · exact Ideal.Quotient.eq.mpr ht
  exact fun a => DFunLike.congr_fun h a

/-- The specialized tensor product has just the single new relation
that the pencil coordinate takes the prescribed value. -/
theorem cut_ker :
    RingHom.ker (π) = Ideal.span {cut L B (algebraMap (A) F (T 1))} := by
  let I := Ideal.span {cut L B (algebraMap (A) F (T 1))}
  apply le_antisymm
  · let D := (R) ⧸ I
    let q := Ideal.Quotient.mkₐ F I
    have : IsScalarTower (A) F D := inferInstance
    let g : B →ₐ[A] D :=
      { (Ideal.Quotient.mk I).comp Algebra.TensorProduct.includeRight.toRingHom with
        commutes' a := by
          refine (restrict_corner I (Ideal.subset_span (Set.mem_singleton _)) a).trans ?_
          change q (algebraMap F (R) (algebraMap (A) F a)) = _
          exact (q.commutes _).trans (IsScalarTower.algebraMap_apply (A) F D a).symm }
    let ψ : F ⊗[A] B →ₐ[F] D := Algebra.TensorProduct.lift (Algebra.ofId F D) g
      (fun _ _ => Commute.all ..)
    have hψ (x : R) : ψ ((π) x) = q x := by
      induction x using TensorProduct.inductionOn with
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
      | tmul x y =>
        change ψ (x ⊗ₜ[A] y) = _
        rw [show ψ (x ⊗ₜ[A] y) = algebraMap F D x * g y from
          Algebra.TensorProduct.lift_tmul _ _ _ _ _, ← q.commutes]
        change q (x ⊗ₜ[L] 1) * q (1 ⊗ₜ[L] y) = _
        rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    exact (hψ x).symm.trans ((congrArg ψ (show (π) x = 0 from hx)).trans (map_zero _))
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [RingHom.mem_ker, cut, map_sub, sub_eq_zero]
    exact DFunLike.congr_fun Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap.symm (T 1)

end Kernel

/-- Evaluation on the geometric fiber, including the distinct point maps
and the scheme-theoretic equation on the original overlap after extending scalars. -/
def SplitCut (L B F : Type) [Field L] [CommRing B] [Field F]
    [Algebra L B] [Algebra L F] [Algebra L[T;T⁻¹] B]
    (t : F) (U : Set (PrimeSpectrum B)) : Prop :=
  ∃ ι : Type, Finite ι ∧ Nonempty ι ∧
    ∃ (v : ι → B →ₐ[L] F) (p : (F ⊗[L] B) →ₐ[F] (ι → F)),
      Function.Injective v ∧ Function.Surjective p ∧
      (∀ f b i, p (f ⊗ₜ[L] b) i = f * v i b) ∧
      (∀ i, PrimeSpectrum.comap (v i).toRingHom ⊥ ∈ U) ∧
      (∀ i, v i (algebraMap L[T;T⁻¹] B (T 1)) = t) ∧
      RingHom.ker p = Ideal.span {cut L B t} ∧
      (⨅ i, RingHom.ker ((Pi.evalAlgHom F (fun _ => F) i).comp p)) = Ideal.span {cut L B t}

section Kernel

variable [Algebra L[T;T⁻¹] F] [IsScalarTower L L[T;T⁻¹] F]

local instance : TensorProduct.CompatibleSMul (A) L F B := TensorProduct.CompatibleSMul.isScalarTower

/-- All the geometric point ideals on the cut are computed on the base
change of the Laurent overlap, with the pencil relation imposed just once. -/
theorem SplitFiber.splitCut {U : Set (PrimeSpectrum B)} (h : SplitFiber (A) B F U) :
    SplitCut L B F (algebraMap (A) F (T 1)) U := by
  obtain ⟨ι, hi, hn, v, e, hv, he, hu⟩ := h
  let π := Algebra.TensorProduct.mapOfCompatibleSMul (A) L F F B
  let p := e.toAlgHom.comp π
  have hs : Function.Surjective p := e.surjective.comp
    (Algebra.TensorProduct.mapOfCompatibleSMul_surjective (A) L F F B)
  have hp : RingHom.ker p = Ideal.span {cut L B (algebraMap (A) F (T 1))} := by
    refine Eq.trans ?_ (cut_ker (L := L) (B := B) (F := F))
    ext x
    change e (π x) = 0 ↔ π x = 0
    exact map_eq_zero_iff e e.injective
  refine ⟨ι, hi, hn, fun i => (v i).restrictScalars L, p, ?_, hs,
    ?_, hu, fun i => (v i).commutes _, hp, ?_⟩
  · intro i j hij
    exact hv (AlgHom.ext fun b => DFunLike.congr_fun hij b)
  · intro f b i
    change e (f ⊗ₜ[A] b) i = f * v i b
    have hf : f ⊗ₜ[A] b = algebraMap F (F ⊗[A] B) f * (1 ⊗ₜ[A] b) := by
      change _ = (f ⊗ₜ[A] (1 : B)) * ((1 : F) ⊗ₜ[A] b)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hf, map_mul, e.commutes, Pi.mul_apply, he]
    rfl
  · rw [← hp]
    ext x
    rw [Ideal.mem_iInf, RingHom.mem_ker]
    exact ⟨fun hx => funext fun i => hx i, fun hx i => congrFun hx i⟩

end Kernel

section Specialize

variable (k : Type) [Field k] [Infinite k] [Algebra k L] [CharZero L]
  [IsAlgClosed F] [Module.Finite L[T;T⁻¹] B]

omit [Infinite k] [CharZero L] [IsAlgClosed F] [Module.Finite L[T;T⁻¹] B] in
theorem atValue_tower (u : kˣ) :
    letI := (atValue k L F u).toAlgebra
    IsScalarTower L L[T;T⁻¹] F := by
  let := (atValue k L F u).toAlgebra
  apply IsScalarTower.of_algebraMap_eq
  intro x
  exact (LaurentPolynomial.eval₂_C _ _ x).symm

omit [Infinite k] [CharZero L] [IsAlgClosed F] [Module.Finite L[T;T⁻¹] B] in
theorem atValue_T (u : kˣ) :
    atValue k L F u (T 1) = algebraMap L F (algebraMap k L u) := by
  unfold atValue
  rw [LaurentPolynomial.eval₂_T, zpow_one]
  rfl

/-- A transverse nonempty cut of the affine pencil overlap by a pencil
value in the original ground field. -/
theorem exists_split_cut [IsReduced B]
    (hinj : Function.Injective (algebraMap (A) B))
    (U : Set (PrimeSpectrum B)) (hU : IsOpen U)
    (hg : ∀ q : PrimeSpectrum B, q.asIdeal.under (A) = ⊥ → q ∈ U) :
    ∃ u : kˣ, SplitCut L B F (algebraMap L F (algebraMap k L u)) U := by
  obtain ⟨u, hs⟩ := exists_split k F hinj U hU hg
  let := (atValue k L F u).toAlgebra
  have : IsScalarTower L (A) F := atValue_tower k u
  refine ⟨u, ?_⟩
  rw [← atValue_T k u]
  exact SplitFiber.splitCut hs

end Specialize

section Point

variable {S ι : Type} [CommRing S] [Algebra F S] [Finite ι]

/-- At any of finitely many rational points, the intersection of their ideals
generates the cotangent space. The evaluation map may come from a smaller
chart, so no surjectivity of the map to the product is required. -/
theorem finite_points_sup_sq (p : S →ₐ[F] (ι → F)) (i : ι) :
    let m := RingHom.ker ((Pi.evalAlgHom F (fun _ => F) i).comp p)
    RingHom.ker p ⊔ m ^ 2 = m := by
  classical
  let := Fintype.ofFinite ι
  intro m
  have hm (x : S) : x ∈ m ↔ p x i = 0 := Iff.rfl
  have hle : RingHom.ker p ≤ m := by
    intro x hx
    exact congrFun (show p x = 0 from hx) i
  refine le_antisymm (sup_le hle (Ideal.pow_le_self (by decide))) ?_
  intro x hx
  have hxi := (hm x).mp hx
  let r := ∏ j, (1 - (p x j)⁻¹ • x)
  have hri : p r i = 1 := by
    simp [r, map_prod, Finset.prod_apply, hxi]
  have hr : r * x ∈ RingHom.ker p := by
    rw [RingHom.mem_ker, map_mul]
    funext j
    rw [Pi.mul_apply]
    by_cases hj : p x j = 0
    · rw [hj, mul_zero]; rfl
    have hz : p r j = 0 := by
      unfold r
      rw [map_prod, Finset.prod_apply]
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp [inv_mul_cancel₀ hj]
    rw [hz, zero_mul]
    rfl
  have hs : 1 - r ∈ m := by
    rw [hm, map_sub, map_one, Pi.sub_apply, hri]
    exact sub_self _
  have hmx : (1 - r) * x ∈ m ^ 2 := by
    rw [sq]
    exact Ideal.mul_mem_mul hs hx
  have he : x = r * x + (1 - r) * x := by rw [sub_mul, one_mul, add_sub_cancel]
  exact Submodule.mem_sup.mpr ⟨_, hr, _, hmx, he.symm⟩

omit [IsScalarTower L L[T;T⁻¹] B] in
/-- On an affine ambient chart mapping to the overlap algebra, pull back
the geometric cut ideal. Its image modulo the square of each point ideal
is the full point ideal modulo that square. -/
theorem cut_sup_sq (s : S →ₐ[F] (R)) (p : (R) →ₐ[F] (ι → F)) (t : F)
    (hp : RingHom.ker p = Ideal.span {cut L B t}) (i : ι) :
    let m := RingHom.ker ((Pi.evalAlgHom F (fun _ => F) i).comp (p.comp s))
    (Ideal.span {cut L B t}).comap s ⊔ m ^ 2 = m := by
  rw [← hp]
  exact finite_points_sup_sq (p.comp s) i

end Point

end CycleQ2IncidencePencilSplit
end

#print axioms CycleQ2IncidencePencilSplit.cut_ker
#print axioms CycleQ2IncidencePencilSplit.exists_split_cut
#print axioms CycleQ2IncidencePencilSplit.cut_sup_sq
