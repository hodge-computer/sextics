import Proposal.FptDerivedBridge
import Proposal.FptResidueLaw

/-!
# Top-Degree Residue Evaluation on Standard Monomial Euler Classes and Trace Binding

This module evaluates `FptResidueLaw.resP3` on the standard monomial Euler 6-cocycle classes
`FptGysinBindP3.stdEulerClass` on `ℙ³_K`, proving

  `resP3 K (stdEulerClass hN e he) = if e = diagExpP3 N then 1 else 0`,

and binds the global trace functional `FptResidueLaw.trT` on `CyclicThreefold K genericH`
through `FptDerivedBridge.trFunTK_of_cyclic` into `FptGysinBindGlobal`.
-/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory HodgeComputer.CechDeRham FptCech FptNormContactMap FptCechOmegaLift
open FptGysinClass FptPurityBadLocus FptGysinBindP3 FptGysinBindGlobal

namespace FptGysinBindRes

/-! ## Part 1: Identification of `p3ChartSecEquiv 0` with `p3Open0123EquivLaurent3` -/

section P3ChartToLaurent3

private abbrev x123PolyK : MvPolynomial (Fin 4) K :=
  MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3

private lemma x123PolyK_mem : x123PolyK ∈ FptCyclicHomotopy.P3Grad K 3 := by
  have h1 := FptCyclicHomotopy.mem_P3Grad_X K 1
  have h2 := FptCyclicHomotopy.mem_P3Grad_X K 2
  have h3 := FptCyclicHomotopy.mem_P3Grad_X K 3
  exact SetLike.mul_mem_graded (SetLike.mul_mem_graded h1 h2) h3

private lemma x0123PolyK_mem :
    MvPolynomial.X (0 : Fin 4) * x123PolyK ∈ FptCyclicHomotopy.P3Grad K 4 :=
  SetLike.mul_mem_graded (FptCyclicHomotopy.mem_P3Grad_X K 0) x123PolyK_mem

private lemma p3StdCover_inter_id_eq_K :
    (FptCyclicHomotopy.p3StdCover K).inter (FptResidueLaw.p3Id4 K) =
      Proj.basicOpen (FptCyclicHomotopy.P3Grad K) (MvPolynomial.X 0 * x123PolyK) := by
  apply TopologicalSpace.Opens.ext; ext x
  simp only [FinAffineCover.inter, x123PolyK, Proj.basicOpen_mul,
    TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff]
  change x ∈ opensInter (FptCyclicHomotopy.p3StdCover K).open_ (FptResidueLaw.p3Id4 K) ↔ _
  rw [mem_opensInter]
  constructor
  · intro h
    exact ⟨h 0, ⟨h 1, h 2⟩, h 3⟩
  · rintro ⟨h0, ⟨h1, h2⟩, h3⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

private lemma awayToSection_comp_awayι_appLE {σ A : Type} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (f : A) {m : ℕ} (hf : f ∈ 𝒜 m) (hm : 0 < m)
    (hle : (⊤ : (Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).Opens) ≤
      (Proj.awayι 𝒜 f hf hm) ⁻¹ᵁ (Proj.basicOpen 𝒜 f)) :
    Proj.awayToSection 𝒜 f ≫
        (Proj.awayι 𝒜 f hf hm).appLE (Proj.basicOpen 𝒜 f) ⊤ hle ≫
        (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).hom =
      𝟙 _ := by
  have hle1 : (⊤ : (Proj.basicOpen 𝒜 f).toScheme.Opens) ≤
      (Proj.basicOpen 𝒜 f).ι ⁻¹ᵁ (Proj.basicOpen 𝒜 f) := fun x _ => x.2
  have hle' : (⊤ : (Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).Opens) ≤
      ((Proj.basicOpenIsoSpec 𝒜 f hf hm).inv ≫ (Proj.basicOpen 𝒜 f).ι) ⁻¹ᵁ
        (Proj.basicOpen 𝒜 f) := hle
  have h1 : (Proj.awayι 𝒜 f hf hm).appLE (Proj.basicOpen 𝒜 f) ⊤ hle =
      (Proj.basicOpen 𝒜 f).ι.appLE (Proj.basicOpen 𝒜 f) ⊤ hle1 ≫
        (Proj.basicOpenIsoSpec 𝒜 f hf hm).inv.appTop := by
    change ((Proj.basicOpenIsoSpec 𝒜 f hf hm).inv ≫ (Proj.basicOpen 𝒜 f).ι).appLE
      (Proj.basicOpen 𝒜 f) ⊤ hle' = _
    rw [Scheme.Hom.comp_appLE (Proj.basicOpenIsoSpec 𝒜 f hf hm).inv (Proj.basicOpen 𝒜 f).ι
      (Proj.basicOpen 𝒜 f) ⊤ hle']
    have hpre : (Proj.basicOpen 𝒜 f).ι ⁻¹ᵁ Proj.basicOpen 𝒜 f = ⊤ :=
      top_le_iff.mp hle1
    have htop_map : (Proj.basicOpen 𝒜 f).ι.app (Proj.basicOpen 𝒜 f) =
        (Proj.basicOpen 𝒜 f).ι.appLE (Proj.basicOpen 𝒜 f) ⊤ hle1 ≫
          (Proj.basicOpen 𝒜 f).toScheme.presheaf.map (eqToHom hpre).op := by
      rw [Scheme.Hom.appLE, Category.assoc, ← Functor.map_comp, ← op_comp]
      have hid : eqToHom hpre ≫ homOfLE hle1 = 𝟙 _ := Subsingleton.elim _ _
      rw [hid, op_id, CategoryTheory.Functor.map_id, Category.comp_id]
    have hle'' : (⊤ : (Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).Opens) ≤
        (Proj.basicOpenIsoSpec 𝒜 f hf hm).inv ⁻¹ᵁ
          ((Proj.basicOpen 𝒜 f).ι ⁻¹ᵁ Proj.basicOpen 𝒜 f) := hle
    rw [htop_map, Category.assoc]
    congr 1
    change (Proj.basicOpen 𝒜 f).toScheme.presheaf.map (eqToHom hpre).op ≫
        (Proj.basicOpenIsoSpec 𝒜 f hf hm).inv.appLE _ ⊤ hle'' = _
    rw [Scheme.Hom.map_appLE]
    rfl
  have htop : (Proj.basicOpen 𝒜 f).ι.appLE (Proj.basicOpen 𝒜 f) ⊤ hle1 =
      (Proj.basicOpen 𝒜 f).topIso.inv := by
    simp only [Scheme.Opens.topIso, Scheme.Hom.appLE, Scheme.Opens.ι_app]
    congr 1
  have hhom : (Proj.basicOpenIsoSpec 𝒜 f hf hm).hom.appTop =
      (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f))).hom ≫
        Proj.awayToSection 𝒜 f ≫ (Proj.basicOpen 𝒜 f).topIso.inv := by
    change (Proj.basicOpenIsoSpec 𝒜 f hf hm).hom.app ⊤ = _
    rw [Proj.basicOpenIsoSpec_hom]
    exact Proj.basicOpenToSpec_app_top 𝒜 f
  have hinv_cancel : (Proj.basicOpenIsoSpec 𝒜 f hf hm).hom.appTop ≫
      (Proj.basicOpenIsoSpec 𝒜 f hf hm).inv.appTop = 𝟙 _ := by
    rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id]
    simp only [Scheme.Hom.appTop, Scheme.Hom.id_app]
  rw [h1, htop]
  calc Proj.awayToSection 𝒜 f ≫
        ((Proj.basicOpen 𝒜 f).topIso.inv ≫ (Proj.basicOpenIsoSpec 𝒜 f hf hm).inv.appTop) ≫
        (Scheme.ΓSpecIso _).hom
      = (Scheme.ΓSpecIso _).inv ≫ ((Scheme.ΓSpecIso _).hom ≫
          Proj.awayToSection 𝒜 f ≫ (Proj.basicOpen 𝒜 f).topIso.inv) ≫
          (Proj.basicOpenIsoSpec 𝒜 f hf hm).inv.appTop ≫ (Scheme.ΓSpecIso _).hom := by
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = (Scheme.ΓSpecIso _).inv ≫ ((Proj.basicOpenIsoSpec 𝒜 f hf hm).hom.appTop ≫
          (Proj.basicOpenIsoSpec 𝒜 f hf hm).inv.appTop) ≫ (Scheme.ΓSpecIso _).hom := by
        rw [← hhom]; simp only [Category.assoc]
    _ = 𝟙 _ := by
        rw [hinv_cancel, Category.id_comp, Iso.inv_hom_id]

private lemma p3ChartSecEquiv_zero_eq_projBasic (z : P3ChartRing 0) :
    p3ChartSecEquiv 0 z =
      FptCyclicHomotopy.projBasicOpenSecEquiv (FptCyclicHomotopy.p3ZeroEquiv K)
        (FptCyclicHomotopy.mem_P3Grad_X K 0) Nat.zero_lt_one z := by
  apply (p3ChartSecEquiv 0).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  symm
  have hle : (⊤ : (Spec (CommRingCat.of (HomogeneousLocalization.Away P3Grad
        (MvPolynomial.X (0 : Fin 4))))).Opens) ≤
      (Proj.awayι P3Grad (MvPolynomial.X (0 : Fin 4))
        (FptCyclicHomotopy.mem_P3Grad_X K 0) Nat.zero_lt_one) ⁻¹ᵁ
        (Proj.basicOpen P3Grad (MvPolynomial.X (0 : Fin 4))) := by
    have hrange : (Proj.awayι P3Grad (MvPolynomial.X (0 : Fin 4))
        (FptCyclicHomotopy.mem_P3Grad_X K 0) Nat.zero_lt_one).opensRange =
        Proj.basicOpen P3Grad (MvPolynomial.X (0 : Fin 4)) :=
      Proj.opensRange_awayι P3Grad _ (FptCyclicHomotopy.mem_P3Grad_X K 0) Nat.zero_lt_one
    rw [← hrange]
    exact (Proj.awayι P3Grad (MvPolynomial.X (0 : Fin 4))
      (FptCyclicHomotopy.mem_P3Grad_X K 0) Nat.zero_lt_one).preimage_opensRange.ge
  change (Proj.awayToSection P3Grad (MvPolynomial.X (0 : Fin 4)) ≫
      (Proj.awayι P3Grad (MvPolynomial.X (0 : Fin 4))
        (FptCyclicHomotopy.mem_P3Grad_X K 0) Nat.zero_lt_one).appLE
        (Proj.basicOpen P3Grad (MvPolynomial.X (0 : Fin 4))) ⊤ hle ≫
      (Scheme.ΓSpecIso _).hom).hom z = z
  rw [awayToSection_comp_awayι_appLE P3Grad (MvPolynomial.X (0 : Fin 4))
    (FptCyclicHomotopy.mem_P3Grad_X K 0) Nat.zero_lt_one hle]
  rfl

private lemma p3Open0123EquivLaurent3_coord_gen (j : Fin 4)
    (hk0 : (FptCyclicHomotopy.p3StdCover K).inter (FptResidueLaw.p3Id4 K) ≤
      Proj.basicOpen (FptCyclicHomotopy.P3Grad K) (MvPolynomial.X (0 : Fin 4))) :
    FptResidueLaw.p3Open0123EquivLaurent3 K
        (secRes (FptCyclicHomotopy.sP3 K) hk0
          (FptCyclicHomotopy.projBasicOpenSecEquiv (FptCyclicHomotopy.p3ZeroEquiv K)
            (FptCyclicHomotopy.mem_P3Grad_X K 0) Nat.zero_lt_one
            (HomogeneousLocalization.Away.mk (FptCyclicHomotopy.P3Grad K)
              (FptCyclicHomotopy.mem_P3Grad_X K 0) 1 (MvPolynomial.X j)
              (by simpa using FptCyclicHomotopy.mem_P3Grad_X K j)))) =
      FptResidueLaw.polyToLaurent3 K (FptCyclicHomotopy.dehomogPoly K 0 (MvPolynomial.X j)) := by
  have hle_0 : Proj.basicOpen (FptCyclicHomotopy.P3Grad K)
        (MvPolynomial.X (0 : Fin 4) * x123PolyK) ≤
      Proj.basicOpen (FptCyclicHomotopy.P3Grad K) (MvPolynomial.X (0 : Fin 4)) := by
    rw [Proj.basicOpen_mul]; exact inf_le_left
  let z0 : FptCyclicHomotopy.ProjSecAway (FptCyclicHomotopy.p3ZeroEquiv K) (MvPolynomial.X (0 : Fin 4)) :=
    HomogeneousLocalization.Away.mk (FptCyclicHomotopy.P3Grad K)
      (FptCyclicHomotopy.mem_P3Grad_X K 0) 1 (MvPolynomial.X j)
      (by simpa using FptCyclicHomotopy.mem_P3Grad_X K j)
  have hres_split : secRes (FptCyclicHomotopy.sP3 K) hk0
        (FptCyclicHomotopy.projBasicOpenSecEquiv (FptCyclicHomotopy.p3ZeroEquiv K)
          (FptCyclicHomotopy.mem_P3Grad_X K 0) Nat.zero_lt_one z0) =
      secRes (FptCyclicHomotopy.sP3 K) (le_of_eq p3StdCover_inter_id_eq_K)
        (secRes (FptCyclicHomotopy.sP3 K) hle_0
          (FptCyclicHomotopy.projBasicOpenSecEquiv (FptCyclicHomotopy.p3ZeroEquiv K)
            (FptCyclicHomotopy.mem_P3Grad_X K 0) Nat.zero_lt_one z0)) := by
    change _ = ((secRes (FptCyclicHomotopy.sP3 K) (le_of_eq p3StdCover_inter_id_eq_K)).comp
      (secRes (FptCyclicHomotopy.sP3 K) hle_0)) _
    rw [secRes_comp]
  rw [hres_split]
  have hproj := FptCyclicHomotopy.projBasicOpenSecEquiv_res (FptCyclicHomotopy.p3ZeroEquiv K)
    (FptCyclicHomotopy.mem_P3Grad_X K 0) Nat.zero_lt_one x123PolyK_mem rfl hle_0 z0
  change FptResidueLaw.p3Open0123EquivLaurent3 K
      (secRes (FptCyclicHomotopy.sP3 K) (le_of_eq p3StdCover_inter_id_eq_K)
        (secRes (FptCyclicHomotopy.sProj (FptCyclicHomotopy.p3ZeroEquiv K)) hle_0
          (FptCyclicHomotopy.projBasicOpenSecEquiv (FptCyclicHomotopy.p3ZeroEquiv K)
            (FptCyclicHomotopy.mem_P3Grad_X K 0) Nat.zero_lt_one z0))) = _
  rw [hproj]
  have haway : FptCyclicHomotopy.projAwayMapAlg (FptCyclicHomotopy.p3ZeroEquiv K)
        x123PolyK_mem rfl z0 =
      FptCyclicHomotopy.ProjSecAway.mk (FptCyclicHomotopy.p3ZeroEquiv K)
        x0123PolyK_mem 1 (MvPolynomial.X j * x123PolyK)
        (by
          have h1 := SetLike.mul_mem_graded (FptCyclicHomotopy.mem_P3Grad_X K j) x123PolyK_mem
          simpa using h1) := by
    apply HomogeneousLocalization.val_injective
    rw [FptCyclicHomotopy.val_projAwayMapAlg]
    simp [FptCyclicHomotopy.ProjSecAway.mk, HomogeneousLocalization.Away.val_mk]
  rw [haway, FptResidueLaw.p3Open0123EquivLaurent3_apply_mk]
  rw [map_mul, map_mul, mul_assoc]
  have hdehom_x123 : FptCyclicHomotopy.dehomogPoly K 0 x123PolyK =
      MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 := by
    simp only [x123PolyK, map_mul,
      show (1 : Fin 4) = (0 : Fin 4).succAbove 0 from rfl,
      show (2 : Fin 4) = (0 : Fin 4).succAbove 1 from rfl,
      show (3 : Fin 4) = (0 : Fin 4).succAbove 2 from rfl,
      FptCyclicHomotopy.dehomogPoly_X_succAbove]
  have hcancel : FptResidueLaw.polyToLaurent3 K (FptCyclicHomotopy.dehomogPoly K 0 x123PolyK) *
      AddMonoidAlgebra.single (fun _ : Fin 3 => -((1 : ℕ) : ℤ)) (1 : K) = 1 := by
    rw [hdehom_x123]
    have h123 : FptResidueLaw.polyToLaurent3 K (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) =
        AddMonoidAlgebra.single (fun _ : Fin 3 => (1 : ℤ)) (1 : K) := by
      have hm : (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 : MvPolynomial (Fin 3) K) =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun _ => (1 : ℕ)) 1 := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_three, map_one, one_mul]
        simp
      rw [hm, FptResidueLaw.polyToLaurent3_monomial]; rfl
    rw [h123, AddMonoidAlgebra.single_mul_single, mul_one]
    have h0 : (fun _ : Fin 3 => (1 : ℤ)) + (fun _ : Fin 3 => -((1 : ℕ) : ℤ)) = 0 := by
      funext _; simp
    rw [h0]; exact AddMonoidAlgebra.one_def.symm
  rw [hcancel, mul_one]

private lemma p3Open0123EquivLaurent3_coord_val (j : Fin 4)
    (hk0 : (FptCyclicHomotopy.p3StdCover K).inter (FptResidueLaw.p3Id4 K) ≤ p3Open 0) :
    FptResidueLaw.p3Open0123EquivLaurent3 K
        (secRes (FptCyclicHomotopy.sP3 K) hk0 (p3ChartSecEquiv 0 (p3CoordAlg 0 j))) =
      FptResidueLaw.polyToLaurent3 K (FptCyclicHomotopy.dehomogPoly K 0 (MvPolynomial.X j)) := by
  rw [p3ChartSecEquiv_zero_eq_projBasic]
  exact p3Open0123EquivLaurent3_coord_gen j hk0

private lemma polyToLaurent3_dehomog_X_zero :
    FptResidueLaw.polyToLaurent3 K (FptCyclicHomotopy.dehomogPoly K 0 (MvPolynomial.X (0 : Fin 4))) = 1 := by
  rw [FptCyclicHomotopy.dehomogPoly_X_self, map_one]

private lemma polyToLaurent3_dehomog_X_succAbove (k : Fin 3) :
    FptResidueLaw.polyToLaurent3 K
        (FptCyclicHomotopy.dehomogPoly K 0 (MvPolynomial.X ((0 : Fin 4).succAbove k))) =
      FptResidueLaw.laurent3T K k := by
  rw [FptCyclicHomotopy.dehomogPoly_X_succAbove, FptResidueLaw.polyToLaurent3_X]

end P3ChartToLaurent3

/-! ## Part 2: Exact Evaluation `resP3 (stdEulerClass hN e he) = δ_{e, diagExpP3 N}` -/

section ResP3StdEuler

private lemma p3StdCover_eq_cyclic :
    FptGysinBindP3.p3StdCover = FptCyclicHomotopy.p3StdCover K := rfl

private structure CommRingBoxRes (L : Type) where
  ring : CommRing L

private lemma hcK_res : (@Field.toCommRing K _) = (inferInstance : CommRing K) := rfl

private lemma sP3_switch_res :
    FptNormContactMap.sP3 =
      FptCyclicHomotopy.sP3 K ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of K c)) hcK_res) := by
  simpa using FptDerivedBridge.sP3_eq_cyclic_sP3

private def wedge3 {L : Type} [c : CommRing L] {A : Type} [CommRing A] [Algebra L A]
    (coeff a1 a2 a3 : A) : DeRhamAlg L A :=
  algebraMap A (DeRhamAlg L A) coeff *
    (ExteriorAlgebra.ι A (KaehlerDifferential.D L A a1) *
      ExteriorAlgebra.ι A (KaehlerDifferential.D L A a2) *
      ExteriorAlgebra.ι A (KaehlerDifferential.D L A a3))

private def isClosedCech {L : Type} [c : CommRing L] {Z : Scheme.{0}}
    {sZ : Z ⟶ Spec (CommRingCat.of L)} (W : FinAffineCover Z) (n : ℤ)
    (x : (cechDeRhamComplex sZ W).obj n) : Prop :=
  (cechDeRhamComplex sZ W).d n x = 0

private def mkHCech {L : Type} [c : CommRing L] {Z : Scheme.{0}} [Z.IsSeparated]
    {sZ : Z ⟶ Spec (CommRingCat.of L)} (hcov : Nonempty (FinAffineCover Z))
    (W : FinAffineCover Z) (n : ℤ) (x : (cechDeRhamComplex sZ W).obj n)
    (hx : isClosedCech W n x) : H_dR sZ hcov n :=
  H_dR_equiv sZ hcov W n ((cechDeRhamComplex sZ W).mkH n x hx)

private lemma mkHCech_eq_of_hcov {L : Type} [c : CommRing L] {Z : Scheme.{0}} [Z.IsSeparated]
    {sZ : Z ⟶ Spec (CommRingCat.of L)} (hcov : Nonempty (FinAffineCover Z))
    (W : FinAffineCover Z) (n : ℤ) (x : (cechDeRhamComplex sZ W).obj n)
    (hx : isClosedCech W n x) :
    H_dR_equiv sZ hcov W n ((cechDeRhamComplex sZ W).mkH n x hx) = mkHCech hcov W n x hx := rfl

/-- Plain function wrapper for `FptResidueLaw.resP3` to avoid base `Semiring` mismatches. -/
private def resP3Fun {L : Type} [Field L] [CharZero L]
    (x : H_dR (FptCyclicHomotopy.sP3 L) ⟨FptCyclicHomotopy.p3StdCover L⟩ 6) : L :=
  FptResidueLaw.resP3 L x

/-- Polymorphic coordinate evaluation of `resP3Fun` after switching `CommRing` instance:
avoids any cross-instance unification inside `deRhamModule`. -/
private lemma resP3Fun_castH_dR_mkH_of_coords {L : Type} [Field L] [CharZero L]
    {c2 : CommRingBoxRes L} (hc : @Field.toCommRing L _ = c2.ring)
    {sZ2 : FptCyclicHomotopy.P3 L ⟶ Spec (@CommRingCat.of L c2.ring)}
    (hsZ : sZ2 = FptCyclicHomotopy.sP3 L ≫ eqToHom (congrArg (fun c => Spec (@CommRingCat.of L c)) hc))
    (hcov2 : Nonempty (FinAffineCover (FptCyclicHomotopy.P3 L)))
    (W2 : FinAffineCover (FptCyclicHomotopy.P3 L)) (hW : W2 = FptCyclicHomotopy.p3StdCover L)
    (c : @KComplex.obj L c2.ring (@cechDeRhamComplex L c2.ring (FptCyclicHomotopy.P3 L) sZ2 W2) 6)
    (hc_closed : @isClosedCech L c2.ring (FptCyclicHomotopy.P3 L) sZ2 W2 6 c)
    (α2 : Fin 4 → Fin W2.m) (hα : HEq α2 (FptResidueLaw.p3Id4 L))
    (coeff a1 a2 a3 : @Sec L c2.ring (FptCyclicHomotopy.P3 L) sZ2 (W2.inter α2))
    (hcoeff : (c 3 3 ⟨rfl⟩ α2).1 = @wedge3 L c2.ring _ _ _ coeff a1 a2 a3)
    (hU : W2.inter α2 = (FptCyclicHomotopy.p3StdCover L).inter (FptResidueLaw.p3Id4 L))
    (ht1 : FptResidueLaw.p3Open0123EquivLaurent3 L (hU ▸ a1) = FptResidueLaw.laurent3T L 0)
    (ht2 : FptResidueLaw.p3Open0123EquivLaurent3 L (hU ▸ a2) = FptResidueLaw.laurent3T L 1)
    (ht3 : FptResidueLaw.p3Open0123EquivLaurent3 L (hU ▸ a3) = FptResidueLaw.laurent3T L 2) :
    resP3Fun (FptDerivedBridge.castH_dR hc hsZ (Subsingleton.elim _ _) 6
      (@mkHCech L c2.ring (FptCyclicHomotopy.P3 L) _ sZ2 hcov2 W2 6 c hc_closed)) =
      AddMonoidAlgebra.coeff
        (FptResidueLaw.p3Open0123EquivLaurent3 L (hU ▸ coeff))
        (fun _ : Fin 3 => (-1 : ℤ)) := by
  rcases c2 with ⟨c2⟩
  dsimp only at hc sZ2 hsZ c hc_closed coeff a1 a2 a3 hcoeff
  subst hc
  subst hW
  have hα' : α2 = FptResidueLaw.p3Id4 L := eq_of_heq hα
  subst hα'
  have hsZ' : sZ2 = FptCyclicHomotopy.sP3 L := by simpa using hsZ
  subst hsZ'
  have hcov' : hcov2 = ⟨FptCyclicHomotopy.p3StdCover L⟩ := Subsingleton.elim _ _
  subst hcov'
  dsimp only [resP3Fun, FptDerivedBridge.castH_dR, mkHCech]
  rw [FptResidueLaw.resP3_mkH L c hc_closed]
  change FptResidueLaw.laurent3Residue L
      (deRhamMap (FptResidueLaw.p3Open0123EquivLaurent3 L).toAlgHom 3
        (c 3 3 ⟨rfl⟩ (FptResidueLaw.p3Id4 L))) = _
  set φ := (FptResidueLaw.p3Open0123EquivLaurent3 L).toAlgHom
  have hmap : deRhamMap φ 3 (c 3 3 ⟨rfl⟩ (FptResidueLaw.p3Id4 L)) =
      φ coeff • FptResidueLaw.vol3 (FptResidueLaw.laurent3Basis L) := by
    apply Subtype.ext
    rw [deRhamMap_coe, hcoeff]
    dsimp only [wedge3]
    simp only [map_mul, deRhamAlgMap_algebraMap, deRhamAlgMap_ι, kaehlerMap_D]
    change algebraMap _ _ (φ coeff) *
        (ExteriorAlgebra.ι _ (KaehlerDifferential.D L _ (φ a1)) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D L _ (φ a2)) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D L _ (φ a3))) = _
    rw [show φ a1 = FptResidueLaw.laurent3T L 0 from ht1,
      show φ a2 = FptResidueLaw.laurent3T L 1 from ht2,
      show φ a3 = FptResidueLaw.laurent3T L 2 from ht3,
      ← Algebra.smul_def,
      ← FptResidueLaw.laurent3Basis_apply L 0,
      ← FptResidueLaw.laurent3Basis_apply L 1,
      ← FptResidueLaw.laurent3Basis_apply L 2]
    rfl
  rw [hmap, FptResidueLaw.laurent3Residue_smul_vol3]
  rfl

private lemma eval_coeff0_laurent3 {R : Type} [CommRing R]
    (φ : R →+* FptResidueLaw.Laurent3 K) (x : Fin 4 → R)
    {N : ℕ} (hN : 1 ≤ N) (e : Fin 4 →₀ ℕ)
    (he : ∑ j : Fin 4, e j = 4 * N - 4)
    (hu : ∀ j : Fin 4, IsUnit (x j ^ N))
    (hφ_coord : ∀ j : Fin 4,
      φ (x j) = if h : j = 0 then (1 : FptResidueLaw.Laurent3 K)
        else FptResidueLaw.laurent3T K (j.pred h)) :
    AddMonoidAlgebra.coeff
        (φ ((∏ j : Fin 4, x j ^ e j) * ∏ j : Fin 4, (hu j).unit⁻¹.1))
        (fun _ : Fin 3 => (-1 : ℤ)) =
      if e = diagExpP3 N then 1 else 0 := by
  have hpowT_e : ∀ (k : Fin 3) (m : ℕ),
      (FptResidueLaw.laurent3T K k) ^ m =
        AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin 3 => ℤ) k (m : ℤ)) (1 : K) := fun k m => by
    induction m with
    | zero =>
      simp only [pow_zero, Nat.cast_zero, Pi.single_zero]
      exact AddMonoidAlgebra.one_def
    | succ m ih =>
      rw [pow_succ, ih, FptResidueLaw.laurent3T, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1; funext r
      by_cases hr : r = k
      · subst hr; simp
      · simp [Pi.single_eq_of_ne hr]
  have hφ_inv : ∀ j : Fin 4,
      φ (hu j).unit⁻¹.1 =
        if h : j = 0 then (1 : FptResidueLaw.Laurent3 K)
        else AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin 3 => ℤ) (j.pred h) (-(N : ℤ))) (1 : K) := fun j => by
    have hmul1 : φ (hu j).unit⁻¹.1 * φ (x j) ^ N = 1 := by
      rw [← map_pow, ← map_mul, (hu j).val_inv_mul, map_one]
    rw [hφ_coord j] at hmul1
    by_cases hj : j = 0
    · simp only [hj, ↓reduceDIte, one_pow, mul_one] at hmul1 ⊢
      exact hmul1
    · simp only [hj, ↓reduceDIte] at hmul1 ⊢
      set k := j.pred hj
      have hinv_cancel :
          AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin 3 => ℤ) k (N : ℤ)) (1 : K) *
          AddMonoidAlgebra.single (Pi.single (M := fun _ : Fin 3 => ℤ) k (-(N : ℤ))) (1 : K) = 1 := by
        rw [AddMonoidAlgebra.single_mul_single, mul_one]
        have h0 : Pi.single (M := fun _ : Fin 3 => ℤ) k (N : ℤ) +
            Pi.single (M := fun _ : Fin 3 => ℤ) k (-(N : ℤ)) = 0 := by
          funext r; by_cases hr : r = k <;> simp [hr]
        rw [h0]; exact AddMonoidAlgebra.one_def.symm
      rw [hpowT_e k N] at hmul1
      have h2 := congrArg (· * AddMonoidAlgebra.single
        (Pi.single (M := fun _ : Fin 3 => ℤ) k (-(N : ℤ))) (1 : K)) hmul1
      simpa [mul_assoc, hinv_cancel] using h2
  have hprod : φ ((∏ j : Fin 4, x j ^ e j) * ∏ j : Fin 4, (hu j).unit⁻¹.1) =
      AddMonoidAlgebra.single (fun k : Fin 3 => (e ((0 : Fin 4).succAbove k) : ℤ) - (N : ℤ)) (1 : K) := by
    rw [map_mul, map_prod, map_prod]
    simp only [map_pow, hφ_coord, hφ_inv, Fin.prod_univ_four, Fin.isValue, ↓reduceDIte,
      Fin.reduceEq, one_pow, one_mul, hpowT_e]
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.single_mul_single]
    simp only [mul_one]
    congr 1; funext k
    fin_cases k <;> simp [sub_eq_add_neg]
  rw [hprod, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hiff : (fun k : Fin 3 => (e ((0 : Fin 4).succAbove k) : ℤ) - (N : ℤ)) = (fun _ : Fin 3 => (-1 : ℤ)) ↔
      e = diagExpP3 N := by
    constructor
    · intro hfun
      have h1 : e 1 = N - 1 := by
        have h := congrFun hfun 0
        change (e 1 : ℤ) - (N : ℤ) = -1 at h
        omega
      have h2 : e 2 = N - 1 := by
        have h := congrFun hfun 1
        change (e 2 : ℤ) - (N : ℤ) = -1 at h
        omega
      have h3 : e 3 = N - 1 := by
        have h := congrFun hfun 2
        change (e 3 : ℤ) - (N : ℤ) = -1 at h
        omega
      have h0 : e 0 = N - 1 := by
        rw [Fin.sum_univ_four] at he
        omega
      ext j; fin_cases j <;> simp [diagExpP3_apply, h0, h1, h2, h3]
    · rintro rfl
      funext k
      simp only [diagExpP3_apply]
      omega
  by_cases h : e = diagExpP3 N
  · have h1 := hiff.mpr h
    simp only [h1, ↓reduceIte]
    simp only [h, ↓reduceIte]
  · have h1 : ¬ ((fun k : Fin 3 => (e ((0 : Fin 4).succAbove k) : ℤ) - (N : ℤ)) = fun _ => (-1 : ℤ)) :=
      fun h' => h (hiff.mp h')
    simp only [h1, ↓reduceIte]
    simp only [h, ↓reduceIte]

/-- **Exact Residue Evaluation on Standard Monomial Euler Classes:**
`resP3 K (stdEulerClass hN e he) = 1` if `e = (N-1, N-1, N-1, N-1)` and `0` otherwise. -/
theorem resP3_stdEulerClass {N : ℕ} (hN : 1 ≤ N) (e : Fin 4 →₀ ℕ)
    (he : ∑ j : Fin 4, e j = 4 * N - 4) :
    resP3Fun
        (FptDerivedBridge.castH_dR hcK_res sP3_switch_res (Subsingleton.elim _ _) 6
          (stdEulerClass hN e he)) =
      if e = diagExpP3 N then 1 else 0 := by
  set hk0 : opensInter p3StdCover.open_ (id : Fin 4 → Fin 4) ≤ p3Open 0 :=
    opensInter_le p3StdCover.open_ id 0
  set x : Fin 4 → Sec sP3 (opensInter p3StdCover.open_ (id : Fin 4 → Fin 4)) :=
    fun j => secRes sP3 hk0 (p3ChartSecEquiv 0 (p3CoordAlg 0 j))
  set hu : ∀ j : Fin 4, IsUnit (x j ^ N) :=
    fun j => (isUnit_p3Coord_on_inter hk0 (opensInter_le p3StdCover.open_ id j)).pow N
  set coeff0 : Sec sP3 (opensInter p3StdCover.open_ (id : Fin 4 → Fin 4)) :=
    (∏ j : Fin 4, x j ^ e j) * ∏ j : Fin 4, (hu j).unit⁻¹.1
  have hcoeff : (stdEulerCocycle N e 3 3 ⟨rfl⟩ (id : Fin 4 → Fin 4)).1 =
      wedge3 coeff0 (x 1) (x 2) (x 3) := by
    rw [stdEulerCocycle_apply_id_eq e]
    change algebraMap _ _ coeff0 * deRhamAlgMap (secRes sP3 hk0) (omegaP3_P3 0).1 = _
    have hω : (omegaP3_P3 0).1 =
        ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (p3ChartSecEquiv 0 (p3CoordAlg 0 1))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (p3ChartSecEquiv 0 (p3CoordAlg 0 2))) *
          ExteriorAlgebra.ι _ (KaehlerDifferential.D K _ (p3ChartSecEquiv 0 (p3CoordAlg 0 3))) := by
      dsimp only [omegaP3_P3]
      simp only [Fin.val_zero, pow_zero, one_smul]
      rfl
    rw [hω]
    simp only [map_mul, deRhamAlgMap_ι, kaehlerMap_D]
    rfl
  have hx_val : ∀ j : Fin 4,
      (FptResidueLaw.p3Open0123EquivLaurent3 K).toRingHom (x j) =
        if h : j = 0 then (1 : FptResidueLaw.Laurent3 K)
        else FptResidueLaw.laurent3T K (j.pred h) := fun j => by
    fin_cases j
    · exact (p3Open0123EquivLaurent3_coord_val 0 hk0).trans polyToLaurent3_dehomog_X_zero
    · exact (p3Open0123EquivLaurent3_coord_val 1 hk0).trans (polyToLaurent3_dehomog_X_succAbove 0)
    · exact (p3Open0123EquivLaurent3_coord_val 2 hk0).trans (polyToLaurent3_dehomog_X_succAbove 1)
    · exact (p3Open0123EquivLaurent3_coord_val 3 hk0).trans (polyToLaurent3_dehomog_X_succAbove 2)
  have hstd : stdEulerClass hN e he =
      mkHCech ⟨p3StdCover⟩ p3StdCover 6 (stdEulerCocycle N e) (stdEulerCocycle_closed hN e he) := by
    unfold stdEulerClass
    apply mkHCech_eq_of_hcov
  rw [hstd]
  refine (resP3Fun_castH_dR_mkH_of_coords (c2 := ⟨inferInstance⟩) hcK_res sP3_switch_res
    ⟨p3StdCover⟩ FptGysinBindP3.p3StdCover p3StdCover_eq_cyclic
    (stdEulerCocycle N e) (stdEulerCocycle_closed hN e he)
    (id : Fin 4 → Fin 4) HEq.rfl coeff0 (x 1) (x 2) (x 3) hcoeff rfl
    (hx_val 1) (hx_val 2) (hx_val 3)).trans ?_
  exact eval_coeff0_laurent3 (FptResidueLaw.p3Open0123EquivLaurent3 K).toRingHom x hN e he hu hx_val

end ResP3StdEuler

/-! ## Part 3: Unconditional Trace Binding on `T_K` via `FptResidueLaw.trT` -/

section TraceBinding

private def trTFun {L : Type} [Field L] [CharZero L]
    {H : MvPolynomial (Fin 4) L} (hS : FptCyclicHomotopy.SmoothSextic L H)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x : H_dR (FptCyclicHomotopy.sT L H hS.isHomog) ⟨FptCyclicHomotopy.tkStdCover L H hS.isHomog⟩ 6) : L :=
  FptResidueLaw.trT hS ζ hζ x

private lemma trTFun_add {L : Type} [Field L] [CharZero L]
    {H : MvPolynomial (Fin 4) L} (hS : FptCyclicHomotopy.SmoothSextic L H)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x y : H_dR (FptCyclicHomotopy.sT L H hS.isHomog) ⟨FptCyclicHomotopy.tkStdCover L H hS.isHomog⟩ 6) :
    trTFun hS ζ hζ (FptDerivedBridge.addHC (c := @Field.toCommRing L _) x y) =
      trTFun hS ζ hζ x + trTFun hS ζ hζ y :=
  map_add (FptResidueLaw.trT hS ζ hζ) x y

private lemma trTFun_smul {L : Type} [Field L] [CharZero L]
    {H : MvPolynomial (Fin 4) L} (hS : FptCyclicHomotopy.SmoothSextic L H)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0) (a : L)
    (x : H_dR (FptCyclicHomotopy.sT L H hS.isHomog) ⟨FptCyclicHomotopy.tkStdCover L H hS.isHomog⟩ 6) :
    trTFun hS ζ hζ (FptDerivedBridge.smulHC (c := @Field.toCommRing L _) a x) =
      a * trTFun hS ζ hζ x :=
  map_smul (FptResidueLaw.trT hS ζ hζ) a x

private lemma trTFun_omega {L : Type} [Field L] [CharZero L]
    {H : MvPolynomial (Fin 4) L} (hS : FptCyclicHomotopy.SmoothSextic L H)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x : H_dR (FptCyclicHomotopy.sT L H hS.isHomog) ⟨FptCyclicHomotopy.tkStdCover L H hS.isHomog⟩ 6) :
    trTFun hS ζ hζ
        (FptDerivedBridge.applyPullbackC (c := @Field.toCommRing L _)
          (FptCyclicHomotopy.omegaTK_comp_sT L H hS.isHomog ζ hζ)
          ⟨FptCyclicHomotopy.tkStdCover L H hS.isHomog⟩
          ⟨FptCyclicHomotopy.tkStdCover L H hS.isHomog⟩ 6 x) =
      trTFun hS ζ hζ x :=
  FptResidueLaw.trT_comp_omega hS ζ hζ x

private lemma trTFun_sigma {L : Type} [Field L] [CharZero L]
    {H : MvPolynomial (Fin 4) L} (hS : FptCyclicHomotopy.SmoothSextic L H)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0) (hσH : FptCyclicHomotopy.sigmaP3Poly L H = H)
    (x : H_dR (FptCyclicHomotopy.sT L H hS.isHomog) ⟨FptCyclicHomotopy.tkStdCover L H hS.isHomog⟩ 6) :
    trTFun hS ζ hζ
        (FptDerivedBridge.applyPullbackC (c := @Field.toCommRing L _)
          (FptCyclicHomotopy.sigmaTK_comp_sT L H hS.isHomog hσH)
          ⟨FptCyclicHomotopy.tkStdCover L H hS.isHomog⟩
          ⟨FptCyclicHomotopy.tkStdCover L H hS.isHomog⟩ 6 x) =
      trTFun hS ζ hζ x :=
  FptResidueLaw.trT_comp_sigma hS ζ hζ hσH x

private lemma trTFun_pullback {L : Type} [Field L] [CharZero L]
    {H : MvPolynomial (Fin 4) L} (hS : FptCyclicHomotopy.SmoothSextic L H)
    (ζ : L) (hζ : ζ ^ 2 + ζ + 1 = 0)
    (x : H_dR (FptCyclicHomotopy.sP3 L) ⟨FptCyclicHomotopy.p3StdCover L⟩ 6) :
    trTFun hS ζ hζ
        (FptDerivedBridge.applyPullbackC (c := @Field.toCommRing L _)
          (FptCyclicHomotopy.piTK_comp_sP3 L H hS.isHomog)
          ⟨FptCyclicHomotopy.tkStdCover L H hS.isHomog⟩
          ⟨FptCyclicHomotopy.p3StdCover L⟩ 6 x) =
      resP3Fun x :=
  FptResidueLaw.trT_comp_pullback hS ζ hζ x

/-- The global algebraic trace functional `H^6_{dR}(T_K / K) → K` transported from
`FptResidueLaw.trT` on `CyclicThreefold K genericH`. -/
def trFunGeneric : H_dR sTK ⟨tkCover4⟩ 6 → K :=
  FptDerivedBridge.trFunTK_of_cyclic
    (trTFun FptDerivedBridge.genericH_smoothSextic zeta3K zeta3K_sq_add_add_one)

theorem trFunGeneric_add (y₁ y₂ : H_dR sTK ⟨tkCover4⟩ 6) :
    trFunGeneric (y₁ + y₂) = trFunGeneric y₁ + trFunGeneric y₂ :=
  FptDerivedBridge.trFunTK_of_cyclic_add
    (trTFun FptDerivedBridge.genericH_smoothSextic zeta3K zeta3K_sq_add_add_one)
    (trTFun_add FptDerivedBridge.genericH_smoothSextic zeta3K zeta3K_sq_add_add_one) y₁ y₂

theorem trFunGeneric_smul (a : K) (y : H_dR sTK ⟨tkCover4⟩ 6) :
    trFunGeneric (a • y) = a * trFunGeneric y :=
  FptDerivedBridge.trFunTK_of_cyclic_smul
    (trTFun FptDerivedBridge.genericH_smoothSextic zeta3K zeta3K_sq_add_add_one)
    (trTFun_smul FptDerivedBridge.genericH_smoothSextic zeta3K zeta3K_sq_add_add_one) a y

theorem trFunGeneric_omega (y : H_dR sTK ⟨tkCover4⟩ 6) :
    trFunGeneric (H_dR_pullback omegaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFunGeneric y :=
  FptDerivedBridge.trFunTK_of_cyclic_omega
    (trTFun FptDerivedBridge.genericH_smoothSextic zeta3K zeta3K_sq_add_add_one)
    (trTFun_omega FptDerivedBridge.genericH_smoothSextic zeta3K zeta3K_sq_add_add_one) y

theorem trFunGeneric_sigma (y : H_dR sTK ⟨tkCover4⟩ 6) :
    trFunGeneric (H_dR_pullback sigmaTK_comp_sTK ⟨tkCover4⟩ ⟨tkCover4⟩ 6 y) = trFunGeneric y :=
  FptDerivedBridge.trFunTK_of_cyclic_sigma
    (trTFun FptDerivedBridge.genericH_smoothSextic zeta3K zeta3K_sq_add_add_one)
    (trTFun_sigma FptDerivedBridge.genericH_smoothSextic zeta3K zeta3K_sq_add_add_one
      FptDerivedBridge.genericH_sigmaP3) y

theorem trFunGeneric_pi {N : ℕ} (hN : 1 ≤ N) (e : Fin 4 →₀ ℕ)
    (he : ∑ j : Fin 4, e j = 4 * N - 4) :
    trFunGeneric (H_dR_pullback piTK_comp_sP3 ⟨tkCover4⟩ ⟨p3StdCover⟩ 6 (stdEulerClass hN e he)) =
      if e = diagExpP3 N then 1 else 0 := by
  unfold trFunGeneric
  rw [FptDerivedBridge.trFunTK_of_cyclic_pi,
    trTFun_pullback FptDerivedBridge.genericH_smoothSextic zeta3K zeta3K_sq_add_add_one]
  exact resP3_stdEulerClass hN e he

/-- Nonvanishing of the `(1, 3)` Künneth component of `gammaGlob_biEigen` from any Artinian
transition matrix on `U₁` whose residue 1-form class `r1OneFormClass` is nonzero. -/
theorem kunnethProj13_gammaGlob_biEigen_ne_zero_of_artSys (S : ArtSysR1)
    (hf : S.f = gensArtR1) (hd : S.d = degsArt4)
    (heta : r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N)) ≠ 0) :
    kunnethProj13 prodDataCxTK ⟨curveCover2⟩ ⟨tkCover4⟩ FptPurityGlobal.hCxTK_cov gammaGlob_biEigen ≠ 0 :=
  kunnethProj13_gammaGlob_biEigen_ne_zero_of_r1OneForm_ne_zero S hf hd
    trFunGeneric trFunGeneric_add trFunGeneric_smul trFunGeneric_omega trFunGeneric_sigma
    (fun e he => trFunGeneric_pi S.hN e he) heta

/-- Existence of a nonzero `(ζ₃, -1)`-bi-eigenvector in `H³_{dR}(CyclicThreefold K genericH / K)`
vanishing on the off-graph affine open `A0_cyclic`, given any Artinian transition matrix on `U₁`
with nonzero residue 1-form class. -/
theorem exists_nonzero_biEigen_res_A0_cyclic_eq_zero_of_artSys (S : ArtSysR1)
    (hf : S.f = gensArtR1) (hd : S.d = degsArt4)
    (heta : r1OneFormClass ((testNumR1P3 * S.A.det).coeff (diagExpP3 S.N)) ≠ 0) :
    ∃ w : FptCyclicHomotopy.H_dR_cyclic_zeta genericH_isHomogeneous zeta3K zeta3K_sq_add_add_one 3,
      w ≠ 0 ∧
      FptDerivedBridge.applyPullbackC (c := @Field.toCommRing K _)
        (FptCyclicHomotopy.sigmaTK_comp_sT K FptSymbols.genericH genericH_isHomogeneous
          FptDerivedBridge.genericH_sigmaP3)
        (FptCyclicHomotopy.tkHasFinAffineCover K FptSymbols.genericH genericH_isHomogeneous)
        (FptCyclicHomotopy.tkHasFinAffineCover K FptSymbols.genericH genericH_isHomogeneous) 3 w.1 =
        FptDerivedBridge.negHC (c := @Field.toCommRing K _) w.1 ∧
      FptDerivedBridge.applyPullbackC (c := @Field.toCommRing K _)
        (f := FptDerivedBridge.jA0_cyclic_to_openTH ≫
          (FptCyclicHomotopy.openTH genericH_isHomogeneous).ι)
        (sX := FptDerivedBridge.A0_cyclic.ι ≫
          FptCyclicHomotopy.sT K FptSymbols.genericH genericH_isHomogeneous)
        (by rw [Category.assoc]; exact FptDerivedBridge.jA0_cyclic_to_openTH_comp_sTH)
        FptDerivedBridge.hA0_cyclic_cov
        (FptCyclicHomotopy.tkHasFinAffineCover K FptSymbols.genericH genericH_isHomogeneous) 3 w.1 =
        FptDerivedBridge.zeroHC (c := @Field.toCommRing K _) :=
  FptDerivedBridge.exists_nonzero_biEigen_res_A0_cyclic_eq_zero
    (kunnethProj13_gammaGlob_biEigen_ne_zero_of_artSys S hf hd heta)

end TraceBinding

end FptGysinBindRes

end
