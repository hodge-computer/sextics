import HodgeComputer.Constructions.CechDeRham.RegularImmersionClass
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Differential charts for regular-immersion classes

Charts on which the local equations of a closed subscheme are part of a system of
differential coordinates supply everything that gluing a supported fundamental class needs
from an application.

* `isPermRegular_of_differentialBasis`: equations whose differentials are part of a basis of
  the Kähler differentials form a permutation-regular sequence, so supported de Rham
  cohomology vanishes below twice the codimension.
* `generatorClass_compat_of_sameIdeal`: two such systems of equations that generate the same
  ideal on an overlap define the same normalized supported class there. Transition matrices
  are produced locally from the differential coordinates and need not be supplied.
* `DifferentialChart`, `exists_differentialAtlas`, `atlasFundamentalClass`: a closed subscheme
  of codimension `q + 2` with a differential chart around each of its points has a supported
  fundamental class in degree `2 * (q + 2)`. It restricts to the normalized class of the
  local equations on every chart (`atlasFundamentalClass_restrict`) and its image in de Rham
  cohomology vanishes on the complement (`pullback_atlasFundamentalClass_to_H_dR`).

The arguments were first carried out for the Pfaffian incidence curve in the accepted solve
of `quadric-contact-residual`. They do not depend on that application and are stated here
for an arbitrary field of characteristic zero and arbitrary codimension at least two.
-/

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace HodgeComputer.CechDeRham

/-- A vector field taking `t` to one makes every element annihilated by `t`
divisible by all powers of `t`. -/
theorem exists_pow_mul_eq_of_derivation_one
    {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    (δ : Derivation K A A) (t : A) (hδ : δ t = 1)
    (x : A) (hx : t * x = 0) (n : ℕ) : ∃ y : A, t ^ n * y = x := by
  induction n with
  | zero => exact ⟨x, by rw [pow_zero, one_mul]⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    have hyzero : t ^ (n + 1) * y = 0 := by
      rw [pow_succ', mul_assoc, hy, hx]
    have hder : t ^ (n + 1) * δ y + ((n + 1 : ℕ) : A) * x = 0 := by
      calc
        _ = δ (t ^ (n + 1) * y) := by
          simp only [δ.leibniz, δ.leibniz_pow, hδ, Nat.add_sub_cancel,
            nsmul_eq_mul, smul_eq_mul, mul_one]
          rw [← hy]
          ring
        _ = 0 := (congrArg δ hyzero).trans (map_zero δ)
    obtain ⟨u, hu⟩ : IsUnit (((n + 1 : ℕ) : A)) := by
      have hc : IsUnit (((n + 1 : ℕ) : K)) :=
        isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
      simpa only [map_natCast] using hc.map (algebraMap K A)
    have heq : (u : A) * x = -(t ^ (n + 1) * δ y) := by
      rw [hu]
      exact eq_neg_of_add_eq_zero_right hder
    refine ⟨-(↑u⁻¹ : A) * δ y, ?_⟩
    calc
      _ = (↑u⁻¹ : A) * (-(t ^ (n + 1) * δ y)) := by ring
      _ = (↑u⁻¹ : A) * ((u : A) * x) := congrArg ((↑u⁻¹ : A) * ·) heq.symm
      _ = x := by rw [← mul_assoc, Units.inv_mul, one_mul]

/-- A coordinate with a dual vector field is a non-zero-divisor in a noetherian
algebra over a characteristic-zero field. -/
theorem mul_eq_zero_of_derivation_one
    {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    [IsNoetherianRing A] (δ : Derivation K A A) (t : A) (hδ : δ t = 1)
    (x : A) (hx : t * x = 0) : x = 0 := by
  let μ : Module.End A A := LinearMap.mulLeft A t
  have hpow (n : ℕ) (y : A) : (μ ^ n) y = t ^ n * y := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change t * (μ ^ n) y = t ^ (n + 1) * y
      rw [ih, pow_succ', mul_assoc]
  obtain ⟨n, hdisj, hn⟩ :=
    ((Module.End.eventually_disjoint_ker_pow_range_pow μ).and
      (Filter.eventually_ge_atTop 1)).exists
  apply Submodule.disjoint_def.mp hdisj x
  · apply LinearMap.mem_ker.mpr
    rw [hpow]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hn)
    calc
      _ = t ^ m * (t * x) := by rw [pow_succ']; ring
      _ = 0 := by rw [hx, mul_zero]
  · obtain ⟨y, hy⟩ := exists_pow_mul_eq_of_derivation_one δ t hδ x hx n
    exact ⟨y, (hpow n y).trans hy⟩

/-- Dual coordinate vector fields imply permutable regularity in a noetherian
algebra over a characteristic-zero field. -/
theorem isPermRegular_of_dual_derivations
    {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    [IsNoetherianRing A] {c : ℕ} (t : Fin c → A)
    (δ : Fin c → Derivation K A A)
    (hδ : ∀ i j, δ i (t j) = if i = j then 1 else 0) : IsPermRegular A t := by
  classical
  intro S i hi x hx
  let I : Ideal A := Ideal.span (t '' (S : Set (Fin c)))
  have hstable (y : A) (hy : y ∈ I) : δ i y ∈ I := by
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨j, hj, rfl⟩ := hz
      have hij : i ≠ j := by
        intro hij
        exact hi (hij.symm ▸ hj)
      rw [hδ, ite_eq_right hij]
      exact I.zero_mem
    | zero => simpa only [map_zero] using I.zero_mem
    | add y z _ _ hy hz => simpa only [map_add] using I.add_mem hy hz
    | smul a y hy ih =>
      change δ i (a * y) ∈ I
      rw [(δ i).leibniz]
      exact I.add_mem (I.mul_mem_left a ih) (I.mul_mem_right _ hy)
  let π : A →ₐ[K] A ⧸ I := Ideal.Quotient.mkₐ K I
  have hd (y : A) (hy : π y = 0) : π (δ i y) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr
      (hstable y (Ideal.Quotient.eq_zero_iff_mem.mp hy))
  let δq : Derivation K (A ⧸ I) (A ⧸ I) :=
    Derivation.liftOfSurjective (f := π) Ideal.Quotient.mk_surjective hd
  have hδq : δq (π (t i)) = 1 := by
    exact (Derivation.liftOfSurjective_apply (f := π) Ideal.Quotient.mk_surjective
      hd (t i)).trans (by simp only [hδ, ite_true, map_one])
  have hxq : π (t i) * π x = 0 := by
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (mul_eq_zero_of_derivation_one δq (π (t i)) hδq (π x) hxq)

/-- On a noetherian characteristic-zero algebra, coordinate differentials extending
to a free basis already imply permutable regularity of the coordinates. -/
theorem isPermRegular_of_differentialBasis
    {K A : Type*} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    [IsNoetherianRing A] {c : ℕ} (t : Fin c → A) {ι : Type*}
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (hb : ∀ i, b (Sum.inl i) = KaehlerDifferential.D K A (t i)) :
    IsPermRegular A t := by
  classical
  let δ (i : Fin c) : Derivation K A A :=
    (b.coord (Sum.inl i)).compDer (KaehlerDifferential.D K A)
  apply isPermRegular_of_dual_derivations t δ
  intro i j
  change b.repr (KaehlerDifferential.D K A (t j)) (Sum.inl i) =
    if i = j then 1 else 0
  rw [← hb j]
  simp only [Module.Basis.repr_self, Finsupp.single_apply, Sum.inl.injEq, eq_comm]

/-- A finite affine cover obtained by compactness from the canonical affine cover. -/
def finiteAffineCoverOfCompact (Y : Scheme.{0}) [CompactSpace Y] : FinAffineCover Y := by
  classical
  let V := Y.affineCover.finiteSubcover
  let e := (Fintype.equivFin V.I₀).symm
  have hAffine (j : V.I₀) : IsAffine (V.X j) := by
    apply Scheme.isAffine_affineCover
  exact {
    m := Fintype.card V.I₀
    open_ := fun i ↦ (V.f (e i)).opensRange
    isAffine := fun i ↦ by
      have : IsAffine (V.X (e i)) := hAffine (e i)
      exact isAffineOpen_opensRange (V.f (e i))
    covers := (Equiv.iSup_comp (g := fun j ↦ (V.f j).opensRange) e).trans V.iSup_opensRange
  }

/-- Empty support satisfies open-subpair purity in every degree. -/
theorem regularImmersionOpenPurity_top {K : Type} [CommRing K] {Y : Scheme.{0}}
    (sY : Y ⟶ Spec (CommRingCat.of K)) (n : ℤ) :
    RegularImmersionOpenPurity sY ⊤ n := by
  intro T Z _ _ sT sZ j _ hj f _ _ hW hT hZ
  have hjtop : j.opensRange = ⊤ := hW.trans (Scheme.Hom.preimage_top f)
  have : IsIso j := isIso_of_isOpenImmersion_of_opensRange_eq_top j hjtop
  exact H_dR_support_vanish_of_isIso hj hT hZ (n - 1)

section GeneralTransitionDeterminants

open scoped Matrix

/-- A matrix fixing differential coordinates is the identity modulo their ideal. -/
theorem matrix_map_eq_one_of_fixed_generators
    {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {c : ℕ} (t : Fin c → A) (δ : Fin c → Derivation K A A)
    (hδ : ∀ i j, δ i (t j) = if i = j then 1 else 0)
    (P : Matrix (Fin c) (Fin c) A) (hP : P.mulVec t = t) :
    P.map (Ideal.Quotient.mk (Ideal.span (Set.range t))) = 1 := by
  classical
  let I := Ideal.span (Set.range t)
  let π := Ideal.Quotient.mk I
  have ht (k : Fin c) : π (t k) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_range_self)
  ext i j
  have h := congrArg (fun x ↦ π (δ j x)) (congrFun hP i)
  change π (δ j (∑ k, P i k * t k)) = π (δ j (t i)) at h
  simpa [map_sum, Derivation.leibniz, hδ, ht, apply_ite, Matrix.map_apply,
    Matrix.one_apply, eq_comm] using h

/-- Two inverse generator changes have determinant invertible along the closed locus.
The determinant need not be a unit on the entire ambient affine scheme. -/
theorem transitionDeterminant_span_eq_top
    {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {c : ℕ} (t u : Fin c → A) (δ : Fin c → Derivation K A A)
    (hδ : ∀ i j, δ i (t j) = if i = j then 1 else 0)
    (M N : Matrix (Fin c) (Fin c) A)
    (hM : M.mulVec u = t) (hN : N.mulVec t = u) :
    Ideal.span (Set.range t ∪ {M.det}) = ⊤ := by
  classical
  let I := Ideal.span (Set.range t)
  let π := Ideal.Quotient.mk I
  have hP : (M * N).mulVec t = t := by
    rw [← Matrix.mulVec_mulVec, hN, hM]
  have hmap := matrix_map_eq_one_of_fixed_generators t δ hδ (M * N) hP
  have hdet : π M.det * π N.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, RingHom.map_det]
    exact (congrArg Matrix.det hmap).trans Matrix.det_one
  have hsub : 1 - M.det * N.det ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (1 - M.det * N.det) = 0
    rw [map_sub, map_one, map_mul, hdet, sub_self]
  let J := Ideal.span (Set.range t ∪ {M.det})
  have hIJ : I ≤ J := Ideal.span_mono Set.subset_union_left
  have hmul : M.det * N.det ∈ J :=
    J.mul_mem_right _ (Ideal.subset_span (Set.mem_union_right _ (Set.mem_singleton _)))
  apply (Ideal.eq_top_iff_one _).mpr
  exact sub_add_cancel 1 (M.det * N.det) ▸ J.add_mem (hIJ hsub) hmul

/-- Equality of finitely generated ideals supplies a matrix relating the generators. -/
theorem exists_transitionMatrix_of_span_eq
    {A : Type*} [CommRing A] {c : ℕ} (t u : Fin c → A)
    (hspan : Ideal.span (Set.range t) = Ideal.span (Set.range u)) :
    ∃ M : Matrix (Fin c) (Fin c) A, M.mulVec u = t := by
  classical
  have hrow (i : Fin c) : ∃ v : Fin c → A, ∑ k, v k * u k = t i := by
    apply Ideal.mem_span_range_iff_exists_fun.mp
    rw [← hspan]
    exact Ideal.mem_span_range_self
  choose M hM using hrow
  exact ⟨M, funext hM⟩

/-- For differential coordinates, equality of ideals supplies the precise determinant
condition needed for comparison after excision along its nonvanishing locus. -/
theorem exists_transitionMatrix_of_differentialBasis
    {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {c : ℕ} (t u : Fin c → A)
    (hspan : Ideal.span (Set.range t) = Ideal.span (Set.range u)) {ι : Type*}
    (b : Module.Basis (Fin c ⊕ ι) A (KaehlerDifferential K A))
    (hb : ∀ i, b (Sum.inl i) = KaehlerDifferential.D K A (t i)) :
    ∃ M : Matrix (Fin c) (Fin c) A,
      M.mulVec u = t ∧ Ideal.span (Set.range u ∪ {M.det}) = ⊤ := by
  classical
  obtain ⟨M, hM⟩ := exists_transitionMatrix_of_span_eq t u hspan
  obtain ⟨N, hN⟩ := exists_transitionMatrix_of_span_eq u t hspan.symm
  let δ (i : Fin c) : Derivation K A A :=
    (b.coord (Sum.inl i)).compDer (KaehlerDifferential.D K A)
  have hδ (i j : Fin c) : δ i (t j) = if i = j then 1 else 0 := by
    change b.repr (KaehlerDifferential.D K A (t j)) (Sum.inl i) = _
    rw [← hb j]
    simp only [Module.Basis.repr_self, Finsupp.single_apply, Sum.inl.injEq, eq_comm]
  refine ⟨M, hM, ?_⟩
  simpa only [Ideal.span_union, hspan] using
    transitionDeterminant_span_eq_top t u δ hδ M N hM hN

/-- A matrix invertible along the closed support preserves the normalized local class.
The principal cover consists of its determinant locus and the generator loci. -/
theorem localRegularImmersionClass_eq_of_matrix_mod_generators
    {K : Type} [Field K] [CharZero K]
    {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {j : Y ⟶ X} [IsOpenImmersion j]
    (hj : j ≫ sX = sY) (hTop : IsAffineOpen (⊤ : X.Opens))
    {q : ℕ} (t : Fin (q + 2) → Sec sX ⊤) (ht : basicOpenSup sX t = j.opensRange)
    (M : Matrix (Fin (q + 2)) (Fin (q + 2)) (Sec sX ⊤))
    (hM : Ideal.span (Set.range t ∪ {M.det}) = ⊤)
    (ht' : basicOpenSup sX (M.mulVec t) = j.opensRange)
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hp : RegularImmersionOpenPurity sX j.opensRange (2 * (q + 2 : ℤ))) :
    localRegularImmersionClassOn hj hTop (M.mulVec t) ht' hX hY =
      localRegularImmersionClassOn hj hTop t ht hX hY := by
  let W := j.opensRange
  let CW := regularImmersionPairCover (j := W.ι) hTop t
    (ht.trans (Scheme.Opens.opensRange_ι W).symm)
  let b : Fin (q + 3) → Sec sX ⊤ := Fin.cons M.det t
  have hb : Ideal.span (Set.range b) = ⊤ := by
    have hrange : Set.range b = Set.range t ∪ {M.det} := by
      ext x
      simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff, b]
      constructor
      · rintro ⟨l, rfl⟩
        refine Fin.cases ?_ (fun k ↦ ?_) l
        · exact Or.inr rfl
        · exact Or.inl ⟨k, rfl⟩
      · rintro (⟨k, rfl⟩ | rfl)
        · exact ⟨k.succ, rfl⟩
        · exact ⟨0, rfl⟩
    rw [hrange]; exact hM
  let V := regularImmersionPrincipalCover sX hTop b hb
  apply localRegularImmersionClassOn_eq_of_canonical_eq hj hTop t _ ht ht' hX hY ⟨CW⟩
  apply localRegularImmersionClass_eq_of_finite_restrict_eq sX V W CW hTop t _ ht ht'
    hX ⟨CW⟩ (hp.finiteAffine V CW)
  intro l
  let D := affineIntersectionCoverSystem V
  let E := D.complementSystem W CW
  let J := finiteAffineSupportInclusion V W CW
  let O := D.open_ (affineChartLabel V l)
  let ρ := secPullback (f := O.ι) (sY := sX) rfl (le_preimage_top O.ι ⊤)
  have hO : O = V.open_ l := affineIntersection_open_chart V l
  have hTopO : IsAffineOpen (⊤ : O.toScheme.Opens) :=
    regularImmersion_isAffineOpen_top (hO.symm ▸ V.isAffine l)
  have htO := ambientRegularImmersionGenerators_model_complement sX J t W ht
    (affineChartLabel V l) rfl
  have htO' := ambientRegularImmersionGenerators_model_complement sX J
    (M.mulVec t) W ht' (affineChartLabel V l) rfl
  by_cases hl : l.1 = 0
  · have hbl : b l = M.det := by
      rcases l with ⟨val, hval⟩
      simp only at hl
      subst hl
      rfl
    have hu : IsUnit (ρ.toRingHom M.det) := by
      rw [← hbl]
      exact isUnit_secPullback_of_range_le_basicOpen (f := O.ι) rfl (b l) (by
        rw [Scheme.Opens.opensRange_ι, hO]; exact le_rfl)
    have hMdet : IsUnit (M.map ρ.toRingHom).det := by
      change IsUnit (ρ.toRingHom.mapMatrix M).det
      rw [← RingHom.map_det]; exact hu
    have hgen : ambientRegularImmersionGenerators sX (M.mulVec t) O =
        (M.map ρ.toRingHom).mulVec (ambientRegularImmersionGenerators sX t O) := by
      funext i
      change ρ.toRingHom (M.mulVec t i) = _
      rw [ρ.toRingHom.map_mulVec]
      rfl
    have htR : basicOpenSup (O.ι ≫ sX)
        ((M.map ρ.toRingHom).mulVec (ambientRegularImmersionGenerators sX t O)) =
        (X.homOfLE (J.open_le (affineChartLabel V l))).opensRange := by
      rw [← hgen]; exact htO'
    have hW : (X.homOfLE (J.open_le (affineChartLabel V l))).opensRange = O.ι ⁻¹ᵁ W := by
      rw [Scheme.opensRange_homOfLE]
      apply TopologicalSpace.Opens.ext
      ext x
      change x.val ∈ W ∧ x.val ∈ O ↔ x.val ∈ W
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, x.property⟩⟩
    have hpO : RegularImmersionOpenPurity (O.ι ≫ sX)
        (X.homOfLE (J.open_le (affineChartLabel V l))).opensRange (2 * (q + 2 : ℤ)) := by
      rw [hW]; exact hp.restrict O.ι rfl
    let Q := E.open_ (affineChartLabel V l)
    have hc := localRegularImmersionClass_eq_of_matrix
      (sX := O.ι ≫ sX) (sY := Q.ι ≫ sX)
      (j := X.homOfLE (J.open_le (affineChartLabel V l)))
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) hTopO
      (ambientRegularImmersionGenerators sX t O) htO (M.map ρ.toRingHom) hMdet htR
      ⟨D.cover (affineChartLabel V l)⟩ ⟨E.cover (affineChartLabel V l)⟩ hpO
    have h1 := localRegularImmersionClassOn_congr
      (j := X.homOfLE (J.open_le (affineChartLabel V l)))
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) hTopO _ _ htO' htR
      ⟨D.cover (affineChartLabel V l)⟩ ⟨E.cover (affineChartLabel V l)⟩ hgen
    exact h1.trans hc
  · have hbl : ∃ k : Fin (q + 2), b l = t k := by
      rcases l with ⟨_ | m, hm⟩
      · exact absurd rfl hl
      · change m + 1 < q + 3 at hm
        exact ⟨⟨m, by omega⟩, rfl⟩
    rcases hbl with ⟨k, hk⟩
    have hO_le_W : O ≤ W := by
      rw [hO]
      change X.basicOpen (secToΓ sX ⊤ (b l)) ≤ j.opensRange
      rw [hk, ← ht]
      exact le_iSup (fun r ↦ X.basicOpen (secToΓ sX ⊤ (t r))) k
    have hQO : E.open_ (affineChartLabel V l) = O := inf_eq_right.mpr hO_le_W
    exact (J.support_subsingleton_of_open_eq sX (affineChartLabel V l) hQO _).elim _ _

/-- Local fundamental classes are independent of differential-coordinate generators
of the same ideal. The matrix is inverted only near the closed support. -/
theorem localRegularImmersionClass_eq_of_sameIdeal
    {K : Type} [Field K] [CharZero K]
    {X Y : Scheme.{0}} [X.IsSeparated] [Y.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
    {j : Y ⟶ X} [IsOpenImmersion j]
    (hj : j ≫ sX = sY) (hTop : IsAffineOpen (⊤ : X.Opens))
    {q : ℕ} (t u : Fin (q + 2) → Sec sX ⊤)
    (ht : basicOpenSup sX t = j.opensRange) (hu : basicOpenSup sX u = j.opensRange)
    (hspan : Ideal.span (Set.range t) = Ideal.span (Set.range u)) {ι : Type*}
    (b : Module.Basis (Fin (q + 2) ⊕ ι) (Sec sX ⊤)
      (KaehlerDifferential K (Sec sX ⊤)))
    (hb : ∀ i, b (Sum.inl i) = KaehlerDifferential.D K (Sec sX ⊤) (t i))
    (hX : Nonempty (FinAffineCover X)) (hY : Nonempty (FinAffineCover Y))
    (hp : RegularImmersionOpenPurity sX j.opensRange (2 * (q + 2 : ℤ))) :
    localRegularImmersionClassOn hj hTop t ht hX hY =
      localRegularImmersionClassOn hj hTop u hu hX hY := by
  obtain ⟨M, hM, hdet⟩ := exists_transitionMatrix_of_differentialBasis t u hspan b hb
  have ht' : basicOpenSup sX (M.mulVec u) = j.opensRange := hM.symm ▸ ht
  simpa only [hM] using localRegularImmersionClass_eq_of_matrix_mod_generators
    hj hTop u hu M hdet ht' hX hY hp

/-- Equality of the restricted ideals and differential coordinates imply compatibility
in the supported restriction system used by `gluedFundamentalClass`. -/
theorem generatorClass_compat_of_sameIdeal
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [X.IsSeparated]
    {L : Type} [DistribLattice L] {D E : AffineOpenCoverSystem X L}
    (j : D.Inclusion E) (sX : X ⟶ Spec (CommRingCat.of K)) {U V UV : L}
    (hUV_L : UV ≤ U) (hUV_R : UV ≤ V)
    (hU : IsAffineOpen (⊤ : (D.open_ U).toScheme.Opens))
    (hV : IsAffineOpen (⊤ : (D.open_ V).toScheme.Opens))
    (hUV : IsAffineOpen (⊤ : (D.open_ UV).toScheme.Opens))
    (hcartU : E.open_ UV = E.open_ U ⊓ D.open_ UV)
    (hcartV : E.open_ UV = E.open_ V ⊓ D.open_ UV)
    {q : ℕ} (tU : Fin (q + 2) → Sec ((D.open_ U).ι ≫ sX) ⊤)
    (tV : Fin (q + 2) → Sec ((D.open_ V).ι ≫ sX) ⊤)
    (htU : basicOpenSup ((D.open_ U).ι ≫ sX) tU =
      (X.homOfLE (j.open_le U)).opensRange)
    (htV : basicOpenSup ((D.open_ V).ι ≫ sX) tV =
      (X.homOfLE (j.open_le V)).opensRange)
    (hspan : Ideal.span (Set.range (D.generatorsRestrict sX hUV_L tU)) =
      Ideal.span (Set.range (D.generatorsRestrict sX hUV_R tV))) {ι : Type}
    (b : Module.Basis (Fin (q + 2) ⊕ ι) (Sec ((D.open_ UV).ι ≫ sX) ⊤)
      (KaehlerDifferential K (Sec ((D.open_ UV).ι ≫ sX) ⊤)))
    (hb : ∀ i, b (Sum.inl i) = KaehlerDifferential.D K
      (Sec ((D.open_ UV).ι ≫ sX) ⊤) (D.generatorsRestrict sX hUV_L tU i))
    (hp : RegularImmersionOpenPurity ((D.open_ UV).ι ≫ sX)
      (X.homOfLE (j.open_le UV)).opensRange (2 * (q + 2 : ℤ))) :
    j.supportRestrict sX hUV_L (2 * (q + 2 : ℤ))
        (j.generatorClass sX U hU tU htU) =
      j.supportRestrict sX hUV_R (2 * (q + 2 : ℤ))
        (j.generatorClass sX V hV tV htV) := by
  have htU' := j.generatorsRestrict_complement sX hUV_L hcartU tU htU
  have htV' := j.generatorsRestrict_complement sX hUV_R hcartV tV htV
  have hresU := j.generatorClass_restrict sX hUV_L hU hUV tU htU htU'
  have hresV := j.generatorClass_restrict sX hUV_R hV hUV tV htV htV'
  have hc := localRegularImmersionClass_eq_of_sameIdeal
    (sX := (D.open_ UV).ι ≫ sX) (sY := (E.open_ UV).ι ≫ sX)
    (j := X.homOfLE (j.open_le UV))
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) hUV
    (D.generatorsRestrict sX hUV_L tU) (D.generatorsRestrict sX hUV_R tV)
    htU' htV' hspan b hb ⟨D.cover UV⟩ ⟨E.cover UV⟩ hp
  exact hresU.trans (hc.trans hresV.symm)

end GeneralTransitionDeterminants

section ChartTransport

open scoped TensorProduct Matrix

variable {K L : Type*} [CommRing K] [CommRing L] [Algebra K L] {σ : Type*}

theorem ideal_comap_top_of_open {Z T : Scheme.{0}} [IsAffine Z] [IsAffine T]
    (I : Z.IdealSheafData) (f : T ⟶ Z) [IsOpenImmersion f] :
    (I.comap f).ideal ⟨⊤, isAffineOpen_top T⟩ =
      (I.ideal ⟨⊤, isAffineOpen_top Z⟩).map f.appTop.hom := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have hm := I.map_ideal (U := ⟨f ''ᵁ ⊤, (isAffineOpen_top T).image_of_isOpenImmersion f⟩)
    (V := ⟨⊤, isAffineOpen_top Z⟩) (le_top : f ''ᵁ ⊤ ≤ ⊤)
  have hf : f.appTop ≫ (f.appIso ⊤).inv =
      Z.presheaf.map (homOfLE (le_top : f ''ᵁ ⊤ ≤ ⊤)).op := by
    have happ : f.appLE ⊤ ⊤ (le_preimage_top f ⊤) = f.appTop := by
      change f.appTop ≫ T.presheaf.map (𝟙 (Opposite.op (⊤ : T.Opens))) = f.appTop
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact happ ▸ f.appLE_appIso_inv (le_preimage_top f ⊤)
  rw [← hm]
  change Ideal.comap (f.appIso ⊤).inv.hom
    ((I.ideal ⟨⊤, isAffineOpen_top Z⟩).map
      (Z.presheaf.map (homOfLE (le_top : f ''ᵁ ⊤ ≤ ⊤)).op).hom) = _
  rw [← hf, CommRingCat.hom_comp, ← Ideal.map_map]
  exact Ideal.comap_map_of_bijective (f.appIso ⊤).inv.hom
    (ConcreteCategory.bijective_of_isIso (f.appIso ⊤).inv)

theorem exists_differentialBasis_of_openPullback
    {K : Type} [CommRing K] {X Y : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (sY : Y ⟶ Spec (CommRingCat.of K))
    (f : X ⟶ Y) [IsOpenImmersion f] (hf : f ≫ sY = sX)
    {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hUV : U ≤ f ⁻¹ᵁ V) {ι τ : Type}
    (b : Module.Basis ι (Sec sY V) (KaehlerDifferential K (Sec sY V)))
    (t : τ → Sec sY V) (j : τ → ι)
    (hb : ∀ k, b (j k) = KaehlerDifferential.D K (Sec sY V) (t k)) :
    ∃ c : Module.Basis ι (Sec sX U) (KaehlerDifferential K (Sec sX U)),
      ∀ k, c (j k) = KaehlerDifferential.D K (Sec sX U) (secPullback hf hUV (t k)) := by
  let A := Sec sY V
  let B := Sec sX U
  let φ : A →ₐ[K] B := secPullback hf hUV
  let : Algebra A B := φ.toRingHom.toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun k ↦ (φ.commutes k).symm)
  have hEt : (algebraMap A B).Etale := f.etale_appLE hV hU hUV
  let : Algebra.Etale A B := RingHom.etale_algebraMap.mp hEt
  refine ⟨(b.baseChange B).map (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A B), fun k ↦ ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
    KaehlerDifferential.mapBaseChange_tmul]
  calc
    _ = KaehlerDifferential.map K K A B (b (j k)) := one_smul B _
    _ = KaehlerDifferential.map K K A B (KaehlerDifferential.D K A (t k)) :=
      congrArg (KaehlerDifferential.map K K A B) (hb k)
    _ = KaehlerDifferential.D K B (algebraMap A B (t k)) := KaehlerDifferential.map_D K K A B _
    _ = _ := rfl

theorem ideal_comap_of_open_appLE {X Y : Scheme.{0}} (I : Y.IdealSheafData)
    (f : X ⟶ Y) [IsOpenImmersion f] {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (e : U ≤ f ⁻¹ᵁ V) :
    (I.comap f).ideal ⟨U, hU⟩ = (I.ideal ⟨V, hV⟩).map (f.appLE V U e).hom := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have hle : f ''ᵁ U ≤ V := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact e hx
  have hm := I.map_ideal (U := ⟨f ''ᵁ U, hU.image_of_isOpenImmersion f⟩) (V := ⟨V, hV⟩) hle
  rw [← hm]
  change Ideal.comap (f.appIso U).inv.hom
    ((I.ideal ⟨V, hV⟩).map (Y.presheaf.map (homOfLE hle).op).hom) = _
  rw [← f.appLE_appIso_inv e, CommRingCat.hom_comp, ← Ideal.map_map]
  exact Ideal.comap_map_of_bijective (f.appIso U).inv.hom
    (ConcreteCategory.bijective_of_isIso (f.appIso U).inv)

def openTopSectionMap {K : Type} [CommRing K] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) {O V : X.Opens} (hOV : O ≤ V) :
    Sec sX V →ₐ[K] Sec (O.ι ≫ sX) ⊤ :=
  secPullback (f := O.ι) rfl (fun x _ ↦ hOV x.property)

theorem openTopSectionMap_basicOpen {K : Type} [CommRing K] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) {O V : X.Opens} (hOV : O ≤ V) (t : Sec sX V) :
    O.toScheme.basicOpen (secToΓ (O.ι ≫ sX) ⊤ (openTopSectionMap sX hOV t)) =
      O.ι ⁻¹ᵁ X.basicOpen (secToΓ sX V t) := by
  exact (Scheme.basicOpen_appLE O.ι ⊤ V _ t).trans (inf_eq_right.mpr le_top)

theorem pullback_generators_complement
    {K : Type} [CommRing K] {X Y : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (sY : Y ⟶ Spec (CommRingCat.of K))
    (f : X ⟶ Y) (hf : f ≫ sY = sX) {V W : Y.Opens}
    (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ V) {c : ℕ} (t : Fin c → Sec sY V)
    (ht : W ⊓ V = ⨆ k, Y.basicOpen (secToΓ sY V (t k))) :
    basicOpenSup sX (secPullback hf e ∘ t) = f ⁻¹ᵁ W := by
  change (⨆ k, X.basicOpen (secToΓ sX ⊤ (secPullback hf e (t k)))) = _
  have hbasic (k : Fin c) : X.basicOpen (secToΓ sX ⊤ (secPullback hf e (t k))) =
      f ⁻¹ᵁ Y.basicOpen (secToΓ sY V (t k)) :=
    (Scheme.basicOpen_appLE f ⊤ V e (t k)).trans (inf_eq_right.mpr le_top)
  simp_rw [hbasic]
  rw [← Scheme.Hom.preimage_iSup, ← ht, Scheme.Hom.preimage_inf, top_le_iff.mp e,
    inf_eq_left.mpr le_top]

def isoPullbackCover {X Y : Scheme.{0}} (Cov : FinAffineCover Y) (e : X ≅ Y) : FinAffineCover X where
  m := Cov.m
  open_ k := e.hom ⁻¹ᵁ Cov.open_ k
  isAffine k := (Cov.isAffine k).preimage e.hom
  covers := by rw [← Scheme.Hom.preimage_iSup, Cov.covers, Scheme.Hom.preimage_top]

theorem appLE_of_hom_eq {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g)
    (V : Y.Opens) (U : X.Opens) (e : U ≤ f ⁻¹ᵁ V) :
    f.appLE V U e = g.appLE V U (h ▸ e) := by
  subst h
  rfl

theorem openTopSectionMap_restrict {K : Type} [CommRing K] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) {O V W : X.Opens} (hOV : O ≤ V) (hVW : V ≤ W) :
    (secPullback (f := X.homOfLE hOV)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) (le_preimage_top _ ⊤)).comp
        (openTopSectionMap sX hVW) = openTopSectionMap sX (hOV.trans hVW) := by
  ext a
  have h := Scheme.Hom.appLE_comp_appLE (X.homOfLE hOV) V.ι W ⊤ ⊤
    (fun x _ ↦ hVW x.property) (le_preimage_top _ ⊤)
  exact congrArg (fun g ↦ g.hom a)
    (h.trans (appLE_of_hom_eq (Scheme.homOfLE_ι X hOV) W ⊤ _))

end ChartTransport

section DifferentialCharts

/-- The complement of the support of an ideal sheaf meets an affine chart in the union of
the basic opens of any generators of the ideal on that chart. -/
theorem inf_eq_iSup_basicOpen_of_ideal_eq_span
    {K : Type} [CommRing K] {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    (I : X.IdealSheafData) {W : X.Opens} (hW : ∀ x : X, x ∈ W ↔ x ∉ I.support)
    {V : X.Opens} (hV : IsAffineOpen V) {σ : Type*} (t : σ → Sec sX V)
    (ht : I.ideal ⟨V, hV⟩ = Ideal.span (Set.range t)) :
    W ⊓ V = ⨆ k, X.basicOpen (secToΓ sX V (t k)) := by
  classical
  let u : σ → Γ(X, V) := fun k ↦ secToΓ sX V (t k)
  have ht' : I.ideal ⟨V, hV⟩ = Ideal.span (Set.range u) := ht
  have hzero : X.zeroLocus (U := V) (I.ideal ⟨V, hV⟩) =
      X.zeroLocus (U := V) (Set.range u) :=
    (congrArg (fun J : Ideal Γ(X, V) ↦ X.zeroLocus (U := V) (J : Set Γ(X, V))) ht').trans
      (X.zeroLocus_span (Set.range u))
  ext x
  constructor
  · rintro ⟨hxW, hxV⟩
    apply Opens.mem_iSup.mpr
    by_contra hall
    push Not at hall
    have hz : x ∈ X.zeroLocus (U := V) (I.ideal ⟨V, hV⟩) := by
      apply hzero.symm ▸ (X.mem_zeroLocus_iff (Set.range u) x).mpr ?_
      rintro _ ⟨k, rfl⟩
      exact hall k
    exact (hW x).mp hxW
      ((Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := ⟨V, hV⟩) hxV).mpr hz)
  · intro hx
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hx
    have hxV : x ∈ V := X.basicOpen_le _ hk
    refine ⟨(hW x).mpr (fun hC ↦ ?_), hxV⟩
    have hz := (Scheme.IdealSheafData.mem_support_iff_of_mem (I := I) (U := ⟨V, hV⟩) hxV).mp hC
    have hz' := (X.mem_zeroLocus_iff (Set.range u) x).mp (hzero ▸ hz)
    exact hz' (u k) ⟨k, rfl⟩ hk

/-- Generators of an ideal sheaf on an affine chart restrict to generators of the pulled
back ideal sheaf on any smaller affine open. -/
theorem openTopSectionMap_ideal
    {K : Type} [CommRing K] {X : Scheme.{0}} (sX : X ⟶ Spec (CommRingCat.of K))
    (I : X.IdealSheafData) {O V : X.Opens} (hO : IsAffineOpen O) (hV : IsAffineOpen V)
    (hOV : O ≤ V) {σ : Type*} (t : σ → Sec sX V)
    (ht : I.ideal ⟨V, hV⟩ = Ideal.span (Set.range t)) :
    (I.comap O.ι).ideal ⟨⊤, regularImmersion_isAffineOpen_top hO⟩ =
      Ideal.span (Set.range (openTopSectionMap sX hOV ∘ t)) := by
  have h := ideal_comap_of_open_appLE I O.ι
    (regularImmersion_isAffineOpen_top hO) hV (fun x _ ↦ hOV x.property)
  exact h.trans ((congrArg (Ideal.map (openTopSectionMap sX hOV).toRingHom) ht).trans
    ((Ideal.map_span _ _).trans (congrArg Ideal.span (Set.range_comp _ _).symm)))

/-- Supported de Rham cohomology of an affine scheme vanishes below twice the number of
equations when their differentials are part of a basis of the Kähler differentials. The
complement of the zero locus may be presented by any open immersion with that image. -/
theorem H_dR_support_vanish_of_differentialBasis
    {K : Type} [Field K] [CharZero K] {T Z : Scheme.{0}} [T.IsSeparated] [Z.IsSeparated]
    (sT : T ⟶ Spec (CommRingCat.of K)) (sZ : Z ⟶ Spec (CommRingCat.of K))
    (j : Z ⟶ T) [IsOpenImmersion j] (hj : j ≫ sT = sZ)
    (hTop : IsAffineOpen (⊤ : T.Opens)) [IsNoetherianRing (Sec sT ⊤)]
    {c r : ℕ} (t : Fin c → Sec sT ⊤) (ht : basicOpenSup sT t = j.opensRange)
    (b : Module.Basis (Fin c ⊕ Fin r) (Sec sT ⊤) (KaehlerDifferential K (Sec sT ⊤)))
    (hb : ∀ k, b (Sum.inl k) = KaehlerDifferential.D K (Sec sT ⊤) (t k))
    (hT : Nonempty (FinAffineCover T)) (hZ : Nonempty (FinAffineCover Z)) (n : ℤ)
    (hn : n < 2 * (c : ℤ)) :
    Subsingleton (H_dR_support hj hT hZ n) := by
  let R := j.opensRange
  let eZ : Z ≅ R.toScheme := IsOpenImmersion.isoOfRangeEq j R.ι (by
    exact (Scheme.Hom.coe_opensRange j).symm.trans
      ((congrArg (fun U : T.Opens ↦ (U : Set T)) (Scheme.Opens.opensRange_ι R).symm).trans
        (Scheme.Hom.coe_opensRange R.ι)))
  have heZ : eZ.hom ≫ R.ι = j := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let hR : Nonempty (FinAffineCover R.toScheme) :=
    ⟨isoPullbackCover (Classical.choice hZ) eZ.symm⟩
  let : LinearOrder (Fin c ⊕ Fin r) :=
    LinearOrder.lift' (finSumFinEquiv (m := c) (n := r)) finSumFinEquiv.injective
  have hvan := H_dR_support_vanish_of_permRegular_affine sT hTop t
    (isPermRegular_of_differentialBasis t b hb) b hb ht.symm hT hR n hn
  let e := H_dR_support_iso hj (sX₂ := sT) (sU₂ := R.ι ≫ sT) rfl
    (Iso.refl T) eZ (Category.id_comp sT)
    (by rw [← Category.assoc, heZ, hj])
    (by simpa only [Iso.refl_hom, Category.comp_id] using heZ) hT hT hZ hR n
  exact @Equiv.subsingleton _ _ e.symm.toEquiv hvan

/-- An affine chart on which a closed subscheme of codimension `q + 2` is cut out by
`q + 2` equations whose differentials are part of a basis of the Kähler differentials. -/
structure DifferentialChart {K : Type} [CommRing K] {X : Scheme.{0}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (I : X.IdealSheafData) (q : ℕ) (V : X.Opens) where
  /-- The chart is affine. -/
  isAffine : IsAffineOpen V
  /-- The local equations of the closed subscheme. -/
  generators : Fin (q + 2) → Sec sX V
  /-- The equations generate the ideal of the closed subscheme on the chart. -/
  ideal_eq : I.ideal ⟨V, isAffine⟩ = Ideal.span (Set.range generators)
  /-- The differentials of the equations are part of a basis of the Kähler differentials. -/
  coordinates : ∃ (r : ℕ) (b : Module.Basis (Fin (q + 2) ⊕ Fin r) (Sec sX V)
      (KaehlerDifferential K (Sec sX V))),
    ∀ k, b (Sum.inl k) = KaehlerDifferential.D K (Sec sX V) (generators k)

/-- The complement of the closed subscheme is the union of the basic opens of the
equations of a differential chart. -/
theorem DifferentialChart.complement
    {K : Type} [CommRing K] {X : Scheme.{0}} {sX : X ⟶ Spec (CommRingCat.of K)}
    {I : X.IdealSheafData} {q : ℕ} {V : X.Opens} (d : DifferentialChart sX I q V)
    {W : X.Opens} (hW : ∀ x : X, x ∈ W ↔ x ∉ I.support) :
    W ⊓ V = ⨆ k, X.basicOpen (secToΓ sX V (d.generators k)) :=
  inf_eq_iSup_basicOpen_of_ideal_eq_span sX I hW d.isAffine d.generators d.ideal_eq

/-- A differential chart satisfies purity below twice the codimension on every open
subpair, in the form consumed by the gluing of supported fundamental classes. -/
theorem DifferentialChart.openPurity
    {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [X.IsSeparated]
    [IsLocallyNoetherian X] {sX : X ⟶ Spec (CommRingCat.of K)}
    {I : X.IdealSheafData} {q : ℕ} {V : X.Opens} (d : DifferentialChart sX I q V)
    {W : X.Opens} (hW : ∀ x : X, x ∈ W ↔ x ∉ I.support) :
    RegularImmersionOpenPurity (V.ι ≫ sX) (V.ι ⁻¹ᵁ W) (2 * (q + 2 : ℤ)) := by
  intro T Z _ _ sT sZ j _ hj f _ hf hjrange hT hZ
  let fA := f ≫ V.ι
  have hfA : fA ≫ sX = sT := (Category.assoc f V.ι sX).trans hf
  let : IsLocallyNoetherian T := isLocallyNoetherian_of_isOpenImmersion fA
  let R := j.opensRange
  let eZ : Z ≅ R.toScheme := IsOpenImmersion.isoOfRangeEq j R.ι (by
    exact (Scheme.Hom.coe_opensRange j).symm.trans
      ((congrArg (fun U : T.Opens ↦ (U : Set T)) (Scheme.Opens.opensRange_ι R).symm).trans
        (Scheme.Hom.coe_opensRange R.ι)))
  have heZ : eZ.hom ≫ R.ι = j := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  let hR : Nonempty (FinAffineCover R.toScheme) :=
    ⟨isoPullbackCover (Classical.choice hZ) eZ.symm⟩
  have hcodim : (2 * ((q + 2 : ℕ) : ℤ)) = 2 * (q + 2 : ℤ) := by push_cast; ring
  have hvan : Subsingleton (H_dR_support (j := R.ι) (sX := sT) rfl hT hR
      (2 * (q + 2 : ℤ) - 1)) := by
    let C := Classical.choice hT
    refine H_dR_support_vanish_of_affine_cover sT C.open_ C.isAffine
      (by rw [C.covers, sup_top_eq]) hT hR (2 * (q + 2 : ℤ)) ?_ (2 * (q + 2 : ℤ) - 1)
      (by omega)
    intro O hOaff _ hO hRO n hn
    let fO := O.ι ≫ fA
    have hfO : fO ≫ sX = O.ι ≫ sT :=
      (Category.assoc O.ι fA sX).trans (congrArg (O.ι ≫ ·) hfA)
    have hOV : (⊤ : O.toScheme.Opens) ≤ fO ⁻¹ᵁ V := fun x _ ↦ (f x.val).property
    obtain ⟨r, b, hb⟩ := d.coordinates
    obtain ⟨bO, hbO⟩ := exists_differentialBasis_of_openPullback (O.ι ≫ sT) sX fO hfO
      (regularImmersion_isAffineOpen_top hOaff) d.isAffine hOV b d.generators Sum.inl hb
    let t := secPullback hfO hOV ∘ d.generators
    have ht : basicOpenSup (O.ι ≫ sT) t =
        (T.homOfLE (inf_le_right : R ⊓ O ≤ O)).opensRange := by
      have hbc := pullback_generators_complement (O.ι ≫ sT) sX fO hfO hOV d.generators
        (d.complement hW)
      have hpre : fO ⁻¹ᵁ W = O.ι ⁻¹ᵁ R := by
        rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, ← hjrange]
      have hrange : (T.homOfLE (inf_le_right : R ⊓ O ≤ O)).opensRange = O.ι ⁻¹ᵁ R := by
        rw [Scheme.opensRange_homOfLE]
        ext x
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, x.property⟩⟩
      exact hbc.trans (hpre.trans hrange.symm)
    let : IsNoetherianRing (Sec (O.ι ≫ sT) ⊤) :=
      IsLocallyNoetherian.component_noetherian
        ⟨⊤, regularImmersion_isAffineOpen_top hOaff⟩
    exact H_dR_support_vanish_of_differentialBasis (O.ι ≫ sT) ((R ⊓ O).ι ≫ sT)
      (T.homOfLE (inf_le_right : R ⊓ O ≤ O)) (by rw [← Category.assoc, Scheme.homOfLE_ι])
      (regularImmersion_isAffineOpen_top hOaff) t ht bO hbO hO hRO n (hcodim ▸ hn)
  let e := H_dR_support_iso hj (sX₂ := sT) (sU₂ := R.ι ≫ sT) rfl
    (Iso.refl T) eZ (Category.id_comp sT)
    (by rw [← Category.assoc, heZ, hj])
    (by simpa only [Iso.refl_hom, Category.comp_id] using heZ) hT hT hZ hR
    (2 * (q + 2 : ℤ) - 1)
  exact @Equiv.subsingleton _ _ e.symm.toEquiv hvan

end DifferentialCharts

section FiniteAffineComplementPurity

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [X.IsSeparated]
variable (sX : X ⟶ Spec (CommRingCat.of K))
variable (V : FinAffineCover X) (W : X.Opens) (CW : FinAffineCover W.toScheme)

omit [Field K] [CharZero K] in
/-- The complement open of the restriction system on a lattice open. -/
theorem finiteAffineSupport_complementRange
    (U : LowerSet (AffineIntersectionIndex.{0} V.m)) :
    (X.homOfLE ((finiteAffineSupportInclusion V W CW).open_le U)).opensRange =
      ((affineIntersectionCoverSystem V).open_ U).ι ⁻¹ᵁ W := by
  rw [Scheme.opensRange_homOfLE]
  ext x
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, x.property⟩⟩

omit [CharZero K] in
/-- Any part of the affine restriction system lying in the complement has zero supported
cohomology, without a regular-sequence hypothesis. -/
theorem finiteAffineSupport_subsingleton_of_le
    (U : LowerSet (AffineIntersectionIndex.{0} V.m))
    (hle : (affineIntersectionCoverSystem V).open_ U ≤ W) (n : ℤ) :
    Subsingleton ((finiteAffineSupportInclusion V W CW).Support sX U n) :=
  (finiteAffineSupportInclusion V W CW).support_subsingleton_of_open_eq sX U
    (inf_eq_right.mpr hle) n

/-- The affine-intersection vanishing required by supported gluing follows from
differential-coordinate charts, allowing separate charts contained in the complement. -/
theorem finiteAffineSupport_purity_of_differentialCharts [IsLocallyNoetherian X] {c : ℕ}
    (hchart : ∀ i : Fin V.m, V.open_ i ≤ W ∨
      ∃ t : Fin c → Sec sX (V.open_ i),
        (W ⊓ V.open_ i = ⨆ j : Fin c, X.basicOpen (secToΓ sX (V.open_ i) (t j))) ∧
        ∃ (r : ℕ) (b : Module.Basis (Fin c ⊕ Fin r) (Sec sX (V.open_ i))
          (KaehlerDifferential K (Sec sX (V.open_ i)))),
          ∀ j : Fin c, b (Sum.inl j) =
            KaehlerDifferential.D K (Sec sX (V.open_ i)) (t j))
    (a : AffineIntersectionIndex.{0} V.m) (n : ℤ) (hn : n < 2 * (c : ℤ)) :
    Subsingleton ((finiteAffineSupportInclusion V W CW).Support sX (LowerSet.Iic a) n) := by
  obtain ⟨i, hi⟩ := a.down.property
  have hO : (affineIntersectionCoverSystem V).open_ (LowerSet.Iic a) =
      affineIntersectionHom V a := finiteBasisOpen_principal _ _
  have hOaff : IsAffineOpen ((affineIntersectionCoverSystem V).open_ (LowerSet.Iic a)) := by
    rw [hO]
    exact affineIntersectionHom_isAffine V a
  have hOV : (affineIntersectionCoverSystem V).open_ (LowerSet.Iic a) ≤ V.open_ i := by
    rw [hO]
    exact Finset.inf_le hi
  rcases hchart i with hle | ⟨t, hWV, r, b, hb⟩
  · exact finiteAffineSupport_subsingleton_of_le sX V W CW (LowerSet.Iic a) (hOV.trans hle) n
  · have : IsNoetherianRing (Sec sX (V.open_ i)) :=
      IsLocallyNoetherian.component_noetherian
        (⟨V.open_ i, V.isAffine i⟩ : X.affineOpens)
    let : LinearOrder (Fin c ⊕ Fin r) :=
      LinearOrder.lift' (finSumFinEquiv (m := c) (n := r)) finSumFinEquiv.injective
    exact H_dR_support_vanish_of_permRegular_open sX (V.isAffine i) t
      (isPermRegular_of_differentialBasis t b hb) b hb hWV hOaff hOV
      ⟨(affineIntersectionCoverSystem V).cover (LowerSet.Iic a)⟩
      ⟨((affineIntersectionCoverSystem V).complementSystem W CW).cover (LowerSet.Iic a)⟩ n hn

omit [Field K] [CharZero K] [X.IsSeparated] in
/-- Finitely many affine opens covering the complement of `W`, together with a finite
affine cover of `W`, form a finite affine cover of the ambient scheme. -/
def coverWithComplement {ι : Type} [Fintype ι] (O : ι → X.Opens)
    (hOaff : ∀ i, IsAffineOpen (O i)) (hO : ∀ x : X, x ∉ W → x ∈ ⨆ i, O i) :
    FinAffineCover X where
  m := Fintype.card (ι ⊕ Fin CW.m)
  open_ i := match (Fintype.equivFin (ι ⊕ Fin CW.m)).symm i with
    | Sum.inl k => O k
    | Sum.inr k => W.ι ''ᵁ CW.open_ k
  isAffine i := by
    cases (Fintype.equivFin (ι ⊕ Fin CW.m)).symm i with
    | inl k => exact hOaff k
    | inr k => exact (CW.isAffine k).image_of_isOpenImmersion W.ι
  covers := by
    classical
    apply top_unique
    intro x _
    by_cases hx : x ∈ W
    · have hcov : (⨆ i : Fin CW.m, W.ι ''ᵁ CW.open_ i) = W := by
        rw [← Scheme.Hom.image_iSup, CW.covers, Scheme.Opens.ι_image_top]
      rw [← hcov] at hx
      obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hx
      exact Opens.mem_iSup.mpr
        ⟨Fintype.equivFin (ι ⊕ Fin CW.m) (Sum.inr k), by
          simpa only [Equiv.symm_apply_apply] using hk⟩
    · obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hO x hx)
      exact Opens.mem_iSup.mpr
        ⟨Fintype.equivFin (ι ⊕ Fin CW.m) (Sum.inl k), by
          simpa only [Equiv.symm_apply_apply] using hk⟩

omit [Field K] [CharZero K] [X.IsSeparated] in
/-- Every chart of `coverWithComplement` is one of the given opens or lies in `W`. -/
theorem coverWithComplement_open {ι : Type} [Fintype ι] (O : ι → X.Opens)
    (hOaff : ∀ i, IsAffineOpen (O i)) (hO : ∀ x : X, x ∉ W → x ∈ ⨆ i, O i)
    (k : Fin (coverWithComplement W CW O hOaff hO).m) :
    (coverWithComplement W CW O hOaff hO).open_ k ≤ W ∨
      ∃ u : ι, (coverWithComplement W CW O hOaff hO).open_ k = O u := by
  cases hl : (Fintype.equivFin (ι ⊕ Fin CW.m)).symm k with
  | inl u =>
      refine Or.inr ⟨u, ?_⟩
      dsimp only [coverWithComplement]
      rw [hl]
  | inr l =>
      have ho : (coverWithComplement W CW O hOaff hO).open_ k = W.ι ''ᵁ CW.open_ l := by
        dsimp only [coverWithComplement]
        rw [hl]
      exact Or.inl (ho ▸ ((W.ι.image_mono (le_top : CW.open_ l ≤ ⊤)).trans
        (Scheme.Opens.ι_image_top W).le))

end FiniteAffineComplementPurity

section AtlasExistence

/-- On a quasi-compact scheme, differential charts around every point outside `W` and a
finite affine cover of `W` give a finite atlas of differential charts and charts contained
in `W`. -/
theorem exists_differentialAtlas {K : Type} [CommRing K] {X : Scheme.{0}} [CompactSpace X]
    (sX : X ⟶ Spec (CommRingCat.of K)) (I : X.IdealSheafData) (W : X.Opens)
    (CW : FinAffineCover W.toScheme) {q : ℕ}
    (hloc : ∀ x : X, x ∉ W → ∃ V : X.Opens, x ∈ V ∧ Nonempty (DifferentialChart sX I q V)) :
    ∃ V : FinAffineCover X, ∀ k : Fin V.m,
      V.open_ k ≤ W ∨ Nonempty (DifferentialChart sX I q (V.open_ k)) := by
  classical
  choose O hxO hO using hloc
  have hcompact : IsCompact ((W : Set X)ᶜ) := W.isOpen.isClosed_compl.isCompact
  obtain ⟨F, hF⟩ := hcompact.elim_finite_subcover
    (fun p : {x : X // x ∉ W} ↦ ((O p.1 p.2 : X.Opens) : Set X))
    (fun p ↦ (O p.1 p.2).isOpen)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxO x hx⟩)
  let Oι : {p : {x : X // x ∉ W} // p ∈ F} → X.Opens := fun p ↦ O p.1.1 p.1.2
  have hOaff : ∀ p, IsAffineOpen (Oι p) :=
    fun p ↦ (Classical.choice (hO p.1.1 p.1.2)).isAffine
  have hcov : ∀ x : X, x ∉ W → x ∈ ⨆ p, Oι p := by
    intro x hx
    obtain ⟨p, hpF, hxp⟩ := Set.mem_iUnion₂.mp (hF hx)
    exact Opens.mem_iSup.mpr ⟨⟨p, hpF⟩, hxp⟩
  refine ⟨coverWithComplement W CW Oι hOaff hcov, fun k ↦ ?_⟩
  rcases coverWithComplement_open W CW Oι hOaff hcov k with hle | ⟨u, hu⟩
  · exact Or.inl hle
  · rw [hu]
    exact Or.inr (hO u.1.1 u.1.2)

end AtlasExistence

section DifferentialAtlas

variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} [X.IsSeparated]
variable (sX : X ⟶ Spec (CommRingCat.of K)) (I : X.IdealSheafData)
variable (V : FinAffineCover X) (W : X.Opens) (CW : FinAffineCover W.toScheme) {q : ℕ}
variable (hchart : ∀ k : Fin V.m, V.open_ k ≤ W ∨
  Nonempty (DifferentialChart sX I q (V.open_ k)))

/-- The differential chart chosen on a chart of the atlas that meets the closed
subscheme. -/
def atlasChart (k : Fin V.m) (hk : ¬ V.open_ k ≤ W) : DifferentialChart sX I q (V.open_ k) :=
  Classical.choice ((hchart k).resolve_left hk)

/-- Local equations on every chart of the atlas: the equations of the chosen differential
chart, or the unit sequence `(1, 0, …, 0)` on a chart contained in the complement. -/
def atlasGenerators (k : Fin V.m) : Fin (q + 2) → Sec sX (V.open_ k) := by
  classical
  exact if hk : V.open_ k ≤ W then Fin.cons 1 (fun _ ↦ 0)
    else (atlasChart sX I V W hchart k hk).generators

omit [CharZero K] [X.IsSeparated] in
/-- Off the complement the local equations are those of the chosen differential chart. -/
theorem atlasGenerators_eq (k : Fin V.m) (hk : ¬ V.open_ k ≤ W) :
    atlasGenerators sX I V W hchart k = (atlasChart sX I V W hchart k hk).generators := by
  classical
  exact dite_eq_right hk

variable (hW : ∀ x : X, x ∈ W ↔ x ∉ I.support)

omit [CharZero K] [X.IsSeparated] in
include hW in
/-- On every chart the complement is the union of the basic opens of the local
equations. -/
theorem atlasGenerators_complement (k : Fin V.m) :
    W ⊓ V.open_ k = ⨆ l, X.basicOpen
      (secToΓ sX (V.open_ k) (atlasGenerators sX I V W hchart k l)) := by
  classical
  by_cases hk : V.open_ k ≤ W
  · rw [inf_eq_right.mpr hk]
    apply le_antisymm
    · have h1 : X.basicOpen (secToΓ sX (V.open_ k)
          (atlasGenerators sX I V W hchart k 0)) = V.open_ k := by
        rw [atlasGenerators, dite_eq_left hk]
        exact X.basicOpen_one
      exact h1.ge.trans (le_iSup (fun l ↦ X.basicOpen
        (secToΓ sX (V.open_ k) (atlasGenerators sX I V W hchart k l))) 0)
    · exact iSup_le fun _ ↦ X.basicOpen_le _
  · rw [atlasGenerators_eq sX I V W hchart k hk]
    exact (atlasChart sX I V W hchart k hk).complement hW

include hchart hW in
/-- The affine-intersection vanishing below twice the codimension for an atlas. -/
theorem atlas_purity [IsLocallyNoetherian X] (a : AffineIntersectionIndex.{0} V.m) (n : ℤ)
    (hn : n < 2 * (q + 2 : ℤ)) :
    Subsingleton ((finiteAffineSupportInclusion V W CW).Support sX (LowerSet.Iic a) n) := by
  classical
  refine finiteAffineSupport_purity_of_differentialCharts sX V W CW (c := q + 2) ?_ a n
    (by push_cast; exact hn)
  intro k
  by_cases hk : V.open_ k ≤ W
  · exact Or.inl hk
  · obtain ⟨r, b, hb⟩ := (atlasChart sX I V W hchart k hk).coordinates
    exact Or.inr ⟨(atlasChart sX I V W hchart k hk).generators,
      (atlasChart sX I V W hchart k hk).complement hW, r, b, hb⟩

/-- The local equations transported to the chart of the restriction system. -/
def atlasModelGenerators (k : Fin V.m) : Fin (q + 2) →
    Sec (((affineIntersectionCoverSystem V).open_ (affineChartLabel V k)).ι ≫ sX) ⊤ :=
  openTopSectionMap sX (affineIntersection_open_chart V k).le ∘
    atlasGenerators sX I V W hchart k

omit [CharZero K] in
include hW in
/-- The transported equations cut out the complement in the restriction system. -/
theorem atlasModelGenerators_complement (k : Fin V.m) :
    basicOpenSup (((affineIntersectionCoverSystem V).open_ (affineChartLabel V k)).ι ≫ sX)
        (atlasModelGenerators sX I V W hchart k) =
      (X.homOfLE ((finiteAffineSupportInclusion V W CW).open_le
        (affineChartLabel V k))).opensRange :=
  (pullback_generators_complement
    (((affineIntersectionCoverSystem V).open_ (affineChartLabel V k)).ι ≫ sX) sX
    ((affineIntersectionCoverSystem V).open_ (affineChartLabel V k)).ι rfl
    (fun x _ ↦ (affineIntersection_open_chart V k).le x.property)
    (atlasGenerators sX I V W hchart k)
    (atlasGenerators_complement sX I V W hchart hW k)).trans
      (finiteAffineSupport_complementRange V W CW _).symm

/-- The normalized local class of the atlas equations on a chart. -/
def atlasLocalClass (k : Fin V.m) :
    (finiteAffineSupportInclusion V W CW).Support sX (affineChartLabel V k)
      (2 * (q + 2 : ℤ)) :=
  (finiteAffineSupportInclusion V W CW).generatorClass sX (affineChartLabel V k)
    (affineChartLabel_isAffine_top V k) (atlasModelGenerators sX I V W hchart k)
    (atlasModelGenerators_complement sX I V W CW hchart hW k)

omit [CharZero K] in
/-- Restricting the transported equations within the restriction system is restricting the
original equations. -/
theorem atlasModelGenerators_restrict (k : Fin V.m)
    {U : LowerSet (AffineIntersectionIndex.{0} V.m)} (h : U ≤ affineChartLabel V k) :
    (affineIntersectionCoverSystem V).generatorsRestrict sX h
        (atlasModelGenerators sX I V W hchart k) =
      openTopSectionMap sX
        ((OrderHomClass.mono (affineIntersectionCoverSystem V).open_ h).trans
          (affineIntersection_open_chart V k).le) ∘ atlasGenerators sX I V W hchart k := by
  funext l
  exact congrArg (fun φ ↦ φ (atlasGenerators sX I V W hchart k l))
    (openTopSectionMap_restrict sX
      (OrderHomClass.mono (affineIntersectionCoverSystem V).open_ h)
      (affineIntersection_open_chart V k).le)

omit [Field K] [CharZero K] in
/-- Overlaps of charts are affine because the ambient scheme is separated. -/
theorem atlasOverlap_isAffine (i k : Fin V.m) :
    IsAffineOpen ((affineIntersectionCoverSystem V).open_
      (affineChartLabel V i ⊓ affineChartLabel V k)) := by
  rw [map_inf]
  change IsAffineOpen (finiteBasisOpen (affineIntersectionHom V) (affineChartLabel V i) ⊓
    finiteBasisOpen (affineIntersectionHom V) (affineChartLabel V k))
  rw [affineIntersection_open_chart, affineIntersection_open_chart]
  exact (V.isAffine i).inf (V.isAffine k)

omit [CharZero K] [X.IsSeparated] in
/-- Off the complement the local equations generate the ideal of the closed subscheme. -/
theorem atlasGenerators_ideal (k : Fin V.m) (hk : ¬ V.open_ k ≤ W) :
    I.ideal ⟨V.open_ k, V.isAffine k⟩ =
      Ideal.span (Set.range (atlasGenerators sX I V W hchart k)) := by
  rw [atlasGenerators_eq sX I V W hchart k hk]
  exact (atlasChart sX I V W hchart k hk).ideal_eq

omit [CharZero K] in
/-- On the overlap of two differential charts the restricted equations generate the same
ideal, the pullback of the ideal sheaf. -/
theorem atlasOverlap_sameIdeal (i k : Fin V.m)
    (hi : ¬ V.open_ i ≤ W) (hk : ¬ V.open_ k ≤ W) :
    Ideal.span (Set.range ((affineIntersectionCoverSystem V).generatorsRestrict sX
        inf_le_left (atlasModelGenerators sX I V W hchart i))) =
      Ideal.span (Set.range ((affineIntersectionCoverSystem V).generatorsRestrict sX
        inf_le_right (atlasModelGenerators sX I V W hchart k))) := by
  rw [atlasModelGenerators_restrict, atlasModelGenerators_restrict]
  exact (openTopSectionMap_ideal sX I (atlasOverlap_isAffine V i k) (V.isAffine i) _
    (atlasGenerators sX I V W hchart i) (atlasGenerators_ideal sX I V W hchart i hi)).symm.trans
      (openTopSectionMap_ideal sX I (atlasOverlap_isAffine V i k) (V.isAffine k) _
        (atlasGenerators sX I V W hchart k) (atlasGenerators_ideal sX I V W hchart k hk))

omit [CharZero K] in
/-- The restricted equations of a differential chart remain part of a basis of the Kähler
differentials on every overlap. -/
theorem atlasOverlap_differentialBasis (i k : Fin V.m) (hi : ¬ V.open_ i ≤ W) :
    ∃ (r : ℕ) (b : Module.Basis (Fin (q + 2) ⊕ Fin r)
      (Sec (((affineIntersectionCoverSystem V).open_
        (affineChartLabel V i ⊓ affineChartLabel V k)).ι ≫ sX) ⊤)
      (KaehlerDifferential K
        (Sec (((affineIntersectionCoverSystem V).open_
          (affineChartLabel V i ⊓ affineChartLabel V k)).ι ≫ sX) ⊤))),
      ∀ l, b (Sum.inl l) = KaehlerDifferential.D K _
        ((affineIntersectionCoverSystem V).generatorsRestrict sX inf_le_left
          (atlasModelGenerators sX I V W hchart i) l) := by
  rw [atlasModelGenerators_restrict, atlasGenerators_eq sX I V W hchart i hi]
  obtain ⟨r, b, hb⟩ := (atlasChart sX I V W hchart i hi).coordinates
  exact ⟨r, exists_differentialBasis_of_openPullback _ sX _ rfl
    (affineChartLabel_inf_isAffine_top V i k) (V.isAffine i) _ b
    (atlasChart sX I V W hchart i hi).generators Sum.inl hb⟩

include hchart hW in
/-- Purity on the overlap of a differential chart with any other chart of the atlas. -/
theorem atlasOverlap_openPurity [IsLocallyNoetherian X] (i k : Fin V.m)
    (hi : ¬ V.open_ i ≤ W) :
    RegularImmersionOpenPurity
      (((affineIntersectionCoverSystem V).open_
        (affineChartLabel V i ⊓ affineChartLabel V k)).ι ≫ sX)
      (X.homOfLE ((finiteAffineSupportInclusion V W CW).open_le
        (affineChartLabel V i ⊓ affineChartLabel V k))).opensRange (2 * (q + 2 : ℤ)) := by
  let hle := (OrderHomClass.mono (affineIntersectionCoverSystem V).open_ (inf_le_left :
    affineChartLabel V i ⊓ affineChartLabel V k ≤ affineChartLabel V i)).trans
      (affineIntersection_open_chart V i).le
  have h := ((atlasChart sX I V W hchart i hi).openPurity hW).restrict
    (X.homOfLE hle) (by rw [← Category.assoc, Scheme.homOfLE_ι])
  rw [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι] at h
  exact (finiteAffineSupport_complementRange V W CW _).symm ▸ h

/-- The local classes of an atlas agree on overlaps: on two differential charts by
equality of the restricted ideals, and trivially when one chart lies in the complement. -/
theorem atlasLocalClass_compatible [IsLocallyNoetherian X] (i k : Fin V.m) :
    (finiteAffineSupportInclusion V W CW).supportRestrict sX inf_le_left (2 * (q + 2 : ℤ))
        (atlasLocalClass sX I V W CW hchart hW i) =
      (finiteAffineSupportInclusion V W CW).supportRestrict sX inf_le_right (2 * (q + 2 : ℤ))
        (atlasLocalClass sX I V W CW hchart hW k) := by
  classical
  let U := affineChartLabel V i ⊓ affineChartLabel V k
  by_cases hi : V.open_ i ≤ W
  · exact @Subsingleton.elim ((finiteAffineSupportInclusion V W CW).Support sX U
      (2 * (q + 2 : ℤ)))
      (finiteAffineSupport_subsingleton_of_le sX V W CW U
        ((OrderHomClass.mono (affineIntersectionCoverSystem V).open_
          (inf_le_left : U ≤ affineChartLabel V i)).trans
            ((affineIntersection_open_chart V i).le.trans hi)) _) _ _
  by_cases hk : V.open_ k ≤ W
  · exact @Subsingleton.elim ((finiteAffineSupportInclusion V W CW).Support sX U
      (2 * (q + 2 : ℤ)))
      (finiteAffineSupport_subsingleton_of_le sX V W CW U
        ((OrderHomClass.mono (affineIntersectionCoverSystem V).open_
          (inf_le_right : U ≤ affineChartLabel V k)).trans
            ((affineIntersection_open_chart V k).le.trans hk)) _) _ _
  obtain ⟨r, b, hb⟩ := atlasOverlap_differentialBasis sX I V W hchart i k hi
  have hcart : ∀ {A B : LowerSet (AffineIntersectionIndex.{0} V.m)}, B ≤ A →
      ((affineIntersectionCoverSystem V).complementSystem W CW).open_ B =
        ((affineIntersectionCoverSystem V).complementSystem W CW).open_ A ⊓
          (affineIntersectionCoverSystem V).open_ B := by
    intro A B hBA
    change W ⊓ (affineIntersectionCoverSystem V).open_ B =
      (W ⊓ (affineIntersectionCoverSystem V).open_ A) ⊓ (affineIntersectionCoverSystem V).open_ B
    rw [inf_assoc, inf_eq_right.mpr (OrderHomClass.mono (affineIntersectionCoverSystem V).open_ hBA)]
  exact generatorClass_compat_of_sameIdeal (finiteAffineSupportInclusion V W CW) sX
    inf_le_left inf_le_right
    (affineChartLabel_isAffine_top V i) (affineChartLabel_isAffine_top V k)
    (affineChartLabel_inf_isAffine_top V i k) (hcart inf_le_left) (hcart inf_le_right)
    (atlasModelGenerators sX I V W hchart i) (atlasModelGenerators sX I V W hchart k)
    (atlasModelGenerators_complement sX I V W CW hchart hW i)
    (atlasModelGenerators_complement sX I V W CW hchart hW k)
    (atlasOverlap_sameIdeal sX I V W hchart i k hi hk) b hb
    (atlasOverlap_openPurity sX I V W CW hchart hW i k hi)

variable (hX : Nonempty (FinAffineCover X)) (hWc : Nonempty (FinAffineCover W.toScheme))

/-- The supported fundamental class of a closed subscheme of codimension `q + 2` glued from
a finite atlas of differential charts and charts contained in the complement. -/
def atlasFundamentalClass [IsLocallyNoetherian X] :
    H_dR_support (j := W.ι) (sX := sX) rfl hX hWc (2 * (q + 2 : ℤ)) :=
  gluedFundamentalClass sX V W CW hX hWc (2 * (q + 2 : ℤ))
    (atlas_purity sX I V W CW hchart hW)
    (atlasLocalClass sX I V W CW hchart hW)
    (atlasLocalClass_compatible sX I V W CW hchart hW)

/-- On every chart the glued class is the normalized class of the local equations. -/
theorem atlasFundamentalClass_restrict [IsLocallyNoetherian X] (k : Fin V.m) :
    finiteAffineSupportRestrict V W CW sX hX hWc (2 * (q + 2 : ℤ)) k
        (atlasFundamentalClass sX I V W CW hchart hW hX hWc) =
      atlasLocalClass sX I V W CW hchart hW k :=
  gluedFundamentalClass_restrict sX V W CW hX hWc (2 * (q + 2 : ℤ))
    (atlas_purity sX I V W CW hchart hW)
    (atlasLocalClass sX I V W CW hchart hW)
    (atlasLocalClass_compatible sX I V W CW hchart hW) k

/-- The image of the glued class in the de Rham cohomology of the ambient scheme
restricts to zero on the complement of the closed subscheme. -/
theorem pullback_atlasFundamentalClass_to_H_dR [IsLocallyNoetherian X] :
    H_dR_pullback (f := W.ι) (sY := sX) rfl hWc hX (2 * (q + 2 : ℤ))
      (H_dR_support_to_H_dR (j := W.ι) (sX := sX) rfl hX hWc (2 * (q + 2 : ℤ))
        (atlasFundamentalClass sX I V W CW hchart hW hX hWc)) = 0 :=
  H_dR_pullback_support_to_H_dR rfl hX hWc (2 * (q + 2 : ℤ)) _

end DifferentialAtlas

end HodgeComputer.CechDeRham
