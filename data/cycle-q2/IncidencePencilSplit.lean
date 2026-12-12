import Mathlib.Algebra.Polynomial.Laurent.Roots
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.ResidueField.Separable
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.Unramified.LocalRing
import Mathlib.RingTheory.Spectrum.Prime.RingHom

/-!
# Split regular fibers of the finite incidence pencil

On the Laurent overlap let the finite algebra of sections be reduced, and
suppose a prescribed open contains the generic fiber. A single nonzero
pencil value in the constant field gives a nonempty fiber in this open,
split into distinct simple points after extending the time field.

Prepared for `fqlx` with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2IncidencePencilSplit

open scoped TensorProduct LaurentPolynomial

section Generic

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  [IsDomain A] [CharZero A] [Module.Finite A B] [IsReduced B]

omit [IsDomain A] in
private theorem unramified_at_zero (q : Ideal B) [q.IsPrime] (hq : q.under A = ⊥) :
    Algebra.IsUnramifiedAt A q := by
  have : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  have hmin : q ∈ minimalPrimes B := by
    have h := Ideal.IsIntegral.mem_minimalPrimes_map_under (R := A) q
    rw [hq, Ideal.map_bot] at h
    exact h
  have : Ring.KrullDimLE 0 (Localization.AtPrime q) :=
    Ring.KrullDimLE.of_isLocalization q hmin _
  have hf : IsField (Localization.AtPrime q) := Ring.KrullDimLE.isField_of_isReduced
  let p := q.under A
  have : CharZero p.ResidueField := by
    apply charZero_of_injective_algebraMap (R := A)
    rw [RingHom.injective_iff_ker_eq_bot, Ideal.ker_algebraMap_residueField]
    exact hq
  let : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver p q
  refine (Algebra.isUnramifiedAt_iff_map_eq A p q).2 ⟨inferInstance, ?_⟩
  rw [show p = ⊥ from hq, Ideal.map_bot, IsLocalRing.isField_iff_maximalIdeal_eq.mp hf]

/-- One principal open of the pencil line controls the entire fiber over
each of its points, including all branches of the finite projection. -/
theorem good_open (U : Set (PrimeSpectrum B)) (hU : IsOpen U)
    (hg : ∀ q : PrimeSpectrum B, q.asIdeal.under A = ⊥ → q ∈ U) :
    ∃ r : A, r ≠ 0 ∧ (↑(PrimeSpectrum.basicOpen (algebraMap A B r)) : Set (PrimeSpectrum B)) ⊆ U ∧
      Algebra.FormallyUnramified A (Localization.Away (algebraMap A B r)) := by
  let W := U ∩ Algebra.unramifiedLocus A B
  let φ := PrimeSpectrum.comap (algebraMap A B)
  have ho : IsOpen W := hU.inter Algebra.isOpen_unramifiedLocus
  have hc : IsClosedMap φ :=
    PrimeSpectrum.isClosedMap_comap_of_isIntegral _ (RingHom.finite_algebraMap.mpr
      (inferInstance : Module.Finite A B)).to_isIntegral
  have h : (⊥ : PrimeSpectrum A) ∈ (φ '' Wᶜ)ᶜ := by
    rintro ⟨q, hq, he⟩
    have h0 : q.asIdeal.under A = ⊥ := congrArg PrimeSpectrum.asIdeal he
    exact hq ⟨hg q h0, unramified_at_zero q.asIdeal h0⟩
  obtain ⟨_, ⟨r, rfl⟩, hr, hr'⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open h
      (hc _ ho.isClosed_compl).isOpen_compl
  have hs : (↑(PrimeSpectrum.basicOpen (algebraMap A B r)) : Set (PrimeSpectrum B)) ⊆ W := by
    intro q hq
    by_contra hn
    exact hr' (show φ q ∈ PrimeSpectrum.basicOpen r from hq) ⟨q, hn, rfl⟩
  exact ⟨r, hr, hs.trans Set.inter_subset_left,
    Algebra.basicOpen_subset_unramifiedLocus_iff.mp (hs.trans Set.inter_subset_right)⟩

end Generic

section Fiber

variable {A B F : Type} [CommRing A] [CommRing B] [Field F]
  [Algebra A B] [Algebra A F] [Module.Finite A B]

private theorem nontrivial_fiber (hinj : Function.Injective (algebraMap A B)) :
    Nontrivial (F ⊗[A] B) := by
  let p : PrimeSpectrum A := ⟨RingHom.ker (algebraMap A F), RingHom.ker_isPrime _⟩
  have : p.asIdeal.IsPrime := p.isPrime
  have hφ := (RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite A B)).to_isIntegral
  have : Nontrivial (p.asIdeal.ResidueField ⊗[A] B) :=
    p.nontrivial_iff_mem_rangeComap.mpr (hφ.comap_surjective hinj p)
  let f : p.asIdeal.ResidueField →ₐ[A] F :=
    Ideal.ResidueField.liftₐ p.asIdeal (Algebra.ofId A F) le_rfl
      (fun _ hx => isUnit_iff_ne_zero.mpr hx)
  let := f.toAlgebra
  have := IsScalarTower.of_algHom f
  let e := Algebra.TensorProduct.cancelBaseChange A p.asIdeal.ResidueField F F B
  exact e.injective.nontrivial

omit [Module.Finite A B] in
private theorem unramified_fiber (r : A) (hr : IsUnit (algebraMap A F r))
    [Algebra.FormallyUnramified A (Localization.Away (algebraMap A B r))] :
    Algebra.FormallyUnramified F (F ⊗[A] B) := by
  let E := F ⊗[A] B
  let g : B →ₐ[A] E := Algebra.TensorProduct.includeRight
  have hu : IsUnit (g (algebraMap A B r)) := by
    rw [g.commutes, IsScalarTower.algebraMap_apply A F E]
    exact hr.map (algebraMap F E)
  let l : Localization.Away (algebraMap A B r) →ₐ[A] E :=
    IsLocalization.Away.liftAlgHom _ hu
  let π : F ⊗[A] Localization.Away (algebraMap A B r) →ₐ[F] E :=
    Algebra.TensorProduct.lift (Algebra.ofId F E) l (fun _ _ => Commute.all ..)
  apply Algebra.FormallyUnramified.of_surjective π
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u + v, map_add _ _ _⟩
  | tmul t b =>
    refine ⟨t ⊗ₜ[A] algebraMap B _ b, ?_⟩
    rw [show π _ = algebraMap F E t * l (algebraMap B _ b) from
      Algebra.TensorProduct.lift_tmul _ _ _ _ _]
    rw [show l (algebraMap B _ b) = g b from IsLocalization.Away.lift_eq _ hu b]
    change (t ⊗ₜ[A] (1 : B)) * ((1 : F) ⊗ₜ[A] b) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The finite fiber is a product of copies of the splitting field.
The coordinates are distinct points of the original algebra over the chosen
value of the pencil. All the coordinates lie in the required open. -/
def SplitFiber (A B F : Type) [CommRing A] [CommRing B] [Field F]
    [Algebra A B] [Algebra A F] (U : Set (PrimeSpectrum B)) : Prop :=
  ∃ ι : Type, Finite ι ∧ Nonempty ι ∧
    ∃ (v : ι → B →ₐ[A] F) (e : (F ⊗[A] B) ≃ₐ[F] (ι → F)),
      Function.Injective v ∧
      (∀ b i, e (1 ⊗ₜ[A] b) i = v i b) ∧
      (∀ i, PrimeSpectrum.comap (v i).toRingHom ⊥ ∈ U)

variable [IsAlgClosed F]

/-- A field value away from the bad divisor has a split nonempty fiber. -/
theorem split_of_avoid (hinj : Function.Injective (algebraMap A B)) (r : A)
    (U : Set (PrimeSpectrum B))
    (hU : (↑(PrimeSpectrum.basicOpen (algebraMap A B r)) : Set (PrimeSpectrum B)) ⊆ U)
    [Algebra.FormallyUnramified A (Localization.Away (algebraMap A B r))]
    (hr : algebraMap A F r ≠ 0) : SplitFiber A B F U := by
  classical
  let E := F ⊗[A] B
  have : Nontrivial E := nontrivial_fiber hinj
  have : Module.Finite F E := Module.Finite.base_change A F B
  have : IsArtinianRing E := isArtinian_of_tower F inferInstance
  have : Algebra.FormallyUnramified F E := unramified_fiber r (isUnit_iff_ne_zero.mpr hr)
  have : Algebra.FormallyEtale F E := Algebra.FormallyEtale.of_formallyUnramified_of_field F E
  let I := PrimeSpectrum E
  let e : E ≃ₐ[F] (I → F) := Algebra.FormallyEtale.equivPiOfIsSepClosed F E
  let o (i : I) : E →ₐ[F] F := (Pi.evalAlgHom F (fun _ : I => F) i).comp e.toAlgHom
  let v (i : I) : B →ₐ[A] F := ((o i).restrictScalars A).comp Algebra.TensorProduct.includeRight
  refine ⟨I, inferInstance, inferInstance, v, e, ?_, fun _ _ => rfl, ?_⟩
  · intro i j hij
    have he : o i = o j := by
      refine Algebra.TensorProduct.ext ?_ hij
      exact AlgHom.ext fun t => ((o i).commutes t).trans ((o j).commutes t).symm
    have hh (u : I → F) : u i = u j := by
      obtain ⟨x, rfl⟩ := e.surjective u
      exact DFunLike.congr_fun he x
    by_contra h
    have := hh (fun t => if i = t then 1 else 0)
    simp [h] at this
  · intro i
    apply hU
    change v i (algebraMap A B r) ≠ 0
    rw [(v i).commutes]
    exact hr

end Fiber

section Laurent

variable (k : Type) {L F : Type} [Field k] [Infinite k] [Field L] [Field F]
  [Algebra k L] [Algebra L F]

/-- The value of the pencil coordinate is taken in the original coefficient field. -/
def atValue (L F : Type) [Field L] [Field F] [Algebra k L] [Algebra L F]
    (u : kˣ) : L[T;T⁻¹] →+* F :=
  LaurentPolynomial.eval₂ (algebraMap L F)
    (Units.map ((algebraMap L F).comp (algebraMap k L)).toMonoidHom u)

theorem exists_value (F : Type) [Field F] [Algebra L F] (r : L[T;T⁻¹]) (hr : r ≠ 0) :
    ∃ u : kˣ, atValue k L F u r ≠ 0 := by
  by_contra! h
  let g : k →+* F := (algebraMap L F).comp (algebraMap k L)
  let p : kˣ → Fˣ := Units.map g.toMonoidHom
  have hi : Function.Injective p := by
    intro x y hxy
    exact Units.ext (g.injective (congrArg Units.val hxy))
  have hu : Set.Infinite (Set.univ : Set kˣ) := by
    have hv : (Set.univ : Set k) \ {0} ⊆ Units.val '' (Set.univ : Set kˣ) := by
      intro x hx
      exact ⟨Units.mk0 x hx.2, Set.mem_univ _, rfl⟩
    exact Set.Infinite.of_image _ ((Set.infinite_univ.sdiff (Set.finite_singleton 0)).mono hv)
  apply hr
  apply LaurentPolynomial.eq_zero_of_infinite_smeval_eq_zero (S := F)
  apply Set.infinite_of_injOn_mapsTo hi.injOn _ hu
  intro x _
  change r.smeval (p x) = 0
  rw [← LaurentPolynomial.eval₂_eq_smeval]
  exact h x

end Laurent

section Specialize

variable (k : Type) [Field k] [Infinite k] {L : Type} [Field L] [Algebra k L]
  [CharZero L] (F : Type) [Field F] [Algebra L F] [IsAlgClosed F]
  {B : Type} [CommRing B] [Algebra L[T;T⁻¹] B] [Module.Finite L[T;T⁻¹] B]

/-- A single constant value of the pencil yields a nonempty split reduced
fiber inside a prescribed open containing the fiber of the generic point. -/
theorem exists_split [IsReduced B]
    (hinj : Function.Injective (algebraMap L[T;T⁻¹] B))
    (U : Set (PrimeSpectrum B)) (hU : IsOpen U)
    (hg : ∀ q : PrimeSpectrum B, q.asIdeal.under L[T;T⁻¹] = ⊥ → q ∈ U) :
    ∃ u : kˣ, letI := (atValue k L F u).toAlgebra
              SplitFiber L[T;T⁻¹] B F U := by
  have : CharZero L[T;T⁻¹] := charZero_of_injective_algebraMap (algebraMap L L[T;T⁻¹]).injective
  obtain ⟨r, hr, hs, hform⟩ := good_open U hU hg
  obtain ⟨u, hu⟩ := exists_value k F r hr
  let := (atValue k L F u).toAlgebra
  exact ⟨u, split_of_avoid hinj r U hs hu⟩

/-- For an integral overlap it is enough that the prescribed open be nonempty. -/
theorem exists_split_of_domain [IsDomain B]
    (hinj : Function.Injective (algebraMap L[T;T⁻¹] B))
    (U : Set (PrimeSpectrum B)) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ u : kˣ, letI := (atValue k L F u).toAlgebra
              SplitFiber L[T;T⁻¹] B F U := by
  have : Algebra.IsIntegral L[T;T⁻¹] B := Algebra.IsIntegral.of_finite _ _
  refine exists_split k F hinj U hU ?_
  intro q hq
  have he : q = ⊥ := by
    apply PrimeSpectrum.ext
    by_contra h
    exact Ideal.IsIntegral.under_ne_bot L[T;T⁻¹] h hq
  rw [he]
  obtain ⟨y, hy⟩ := hne
  exact ((PrimeSpectrum.le_iff_specializes ⊥ y).mp bot_le).mem_open hU hy

end Specialize

end CycleQ2IncidencePencilSplit
end

#print axioms CycleQ2IncidencePencilSplit.exists_split
#print axioms CycleQ2IncidencePencilSplit.exists_split_of_domain
