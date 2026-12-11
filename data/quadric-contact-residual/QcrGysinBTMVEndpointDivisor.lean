import Proposal.QcrGysinBTMVConnecting

/-! The divisor endpoint of the fixed supported Mayer–Vietoris roof. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry HodgeComputer.CechDeRham
open QcrSymbols QcrCurveIncidence QcrTraceForm QcrTraceFormInstance
open QcrGysinClass hiding sX hX
open QcrGysinBT QcrGysinBTFinal QcrGysinBinding
open QcrGysinBTNormalCup QcrGysinBTGlobalBridge
open QcrGysinBTGlobalBridgeClose QcrGysinBTGlobalBridgeSeal
open QcrGysinBTGlobalSupportEnlarge QcrGysinBTGlobalEnlargeDet
open QcrGysinBTCurveMVSign QcrGysinBTMVSourceFactor
open QcrHypersurfaceBridge (sX hX)

attribute [local irreducible] H_dR H_dR_support H_dR_pullback
attribute [local irreducible] H_dR.addCommGroup H_dR.module
attribute [local irreducible] instAddCommGroupH_dR_support instModuleH_dR_support
attribute [local irreducible] sAmbientP5L sAmbientXL ambientToProjective
attribute [local irreducible] supportedDivisorGysin incidenceSupportedCup
attribute [local irreducible] H_dR_support_to_H_dR H_dR_support_equiv H_dR_equiv
attribute [local irreducible] projectiveDivisorRestrictionHom
attribute [local irreducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local irreducible] projectiveCurveComplement projectiveHypersurfaceComplement
attribute [local irreducible] ambientIncidenceClass
attribute [local irreducible] KComplex.fib cechDeRhamComplex cechDeRhamBicomplex
attribute [local irreducible] KChainMap.mapH KComplex.fibMap KComplex.fibProj
attribute [local irreducible] Sec Sec.commRing Sec.algebra
attribute [local irreducible] δ_MV monicMayerVietorisConnecting
attribute [local irreducible] curveToMonicSupportEnlarge
attribute [local irreducible] QcrGysinBTDivisorRoofClose.curveSupportExcision
attribute [local irreducible] QcrGysinBTDivisorRoofClose.monicSupportEnlarge

namespace QcrGysinBTMVEndpointDivisor

open QcrGysinBTMVConnectingBridge QcrGysinBTMVConnectingEnd
open QcrGysinBTMVConnectingSeal QcrGysinBTDivisorRoofClose
open QcrGysinBTOverlapDivisorBridge QcrGysinBTCoherentEnlarge

section Presentations

attribute [local semireducible] KComplex.fib KComplex.fibMap

variable {K : Type} [CommRing K]

/-- A complement inclusion of separated `K`-schemes. -/
structure Pair (K : Type) [CommRing K] where
  Y : Scheme
  V : Scheme
  [sepY : Y.IsSeparated]
  [sepV : V.IsSeparated]
  sY : Y ⟶ Spec (CommRingCat.of K)
  sV : V ⟶ Spec (CommRingCat.of K)
  j : V ⟶ Y
  hj : j ≫ sY = sV

attribute [instance] Pair.sepY Pair.sepV

/-- A morphism of pairs, written in the direction of pullback of cochains. -/
structure Pair.Hom (p q : Pair K) where
  g : q.Y ⟶ p.Y
  gV : q.V ⟶ p.V
  hg : g ≫ p.sY = q.sY
  hgV : gV ≫ p.sV = q.sV
  sq : q.j ≫ g = gV ≫ p.j

theorem Pair.Hom.ext' {p q : Pair K} (a b : p.Hom q) (hg : a.g = b.g) (hgV : a.gV = b.gV) :
    a = b := by
  cases a
  cases b
  cases hg
  cases hgV
  rfl

/-- The identity morphism of a pair. -/
def Pair.Hom.id (p : Pair K) : p.Hom p where
  g := 𝟙 p.Y
  gV := 𝟙 p.V
  hg := Category.id_comp _
  hgV := Category.id_comp _
  sq := (Category.comp_id _).trans (Category.id_comp _).symm

/-- Composition of morphisms of pairs. -/
def Pair.Hom.comp {p q r : Pair K} (a : p.Hom q) (b : q.Hom r) : p.Hom r where
  g := b.g ≫ a.g
  gV := b.gV ≫ a.gV
  hg := by rw [Category.assoc, a.hg, b.hg]
  hgV := by rw [Category.assoc, a.hgV, b.hgV]
  sq := by rw [← Category.assoc, b.sq, Category.assoc, a.sq, Category.assoc]

/-- A compatible pair of finite affine covers. -/
structure Pres (p : Pair K) where
  whole : FinAffineCover p.Y
  off : FinAffineCover p.V
  index : Fin off.m → Fin whole.m
  le : ∀ i, off.open_ i ≤ p.j ⁻¹ᵁ whole.open_ (index i)

variable {p q r : Pair K}

/-- The supported complex of a presentation. -/
def Pres.complex (P : Pres p) : KComplex K :=
  supportComplex p.hj P.whole P.off P.index P.le

/-- A strict morphism of presentations over a morphism of pairs. -/
structure Pres.Mor (P : Pres p) (Q : Pres q) (a : p.Hom q) where
  whole : Fin Q.whole.m → Fin P.whole.m
  off : Fin Q.off.m → Fin P.off.m
  whole_le : ∀ i, Q.whole.open_ i ≤ a.g ⁻¹ᵁ P.whole.open_ (whole i)
  off_le : ∀ i, Q.off.open_ i ≤ a.gV ⁻¹ᵁ P.off.open_ (off i)
  comm : P.index ∘ off = whole ∘ Q.index

/-- The induced map of supported complexes. -/
def Pres.Mor.map {P : Pres p} {Q : Pres q} {a : p.Hom q} (m : P.Mor Q a) :
    KChainMap P.complex Q.complex :=
  KComplex.fibMap
    (pullbackChainMap a.hg Q.whole P.whole m.whole m.whole_le)
    (pullbackChainMap a.hgV Q.off P.off m.off m.off_le)
    (pullbackChainMap_square a.hg p.hj q.hj a.hgV a.sq
      P.whole Q.whole P.off Q.off m.whole m.whole_le
      P.index P.le Q.index Q.le m.off m.off_le m.comm.symm)

theorem Pres.Mor.quasiIso {P : Pres p} {Q : Pres q} {a : p.Hom q} (m : P.Mor Q a)
    (hw : (pullbackChainMap a.hg Q.whole P.whole m.whole m.whole_le).IsQuasiIso)
    (ho : (pullbackChainMap a.hgV Q.off P.off m.off m.off_le).IsQuasiIso) :
    m.map.IsQuasiIso :=
  KComplex.fibMap_isQuasiIso _ _ _ hw ho

attribute [local irreducible] pullbackChainMap

private theorem fibMap_square_eq {A₁ B₁ A₂ B₂ A₃ B₃ A₄ B₄ : KComplex K}
    {f₁ : KChainMap A₁ B₁} {f₂ : KChainMap A₂ B₂} {f₃ : KChainMap A₃ B₃} {f₄ : KChainMap A₄ B₄}
    {u₁₂ : KChainMap A₁ A₂} {v₁₂ : KChainMap B₁ B₂} (h₁₂ : f₂.comp u₁₂ = v₁₂.comp f₁)
    {u₂₄ : KChainMap A₂ A₄} {v₂₄ : KChainMap B₂ B₄} (h₂₄ : f₄.comp u₂₄ = v₂₄.comp f₂)
    {u₁₃ : KChainMap A₁ A₃} {v₁₃ : KChainMap B₁ B₃} (h₁₃ : f₃.comp u₁₃ = v₁₃.comp f₁)
    {u₃₄ : KChainMap A₃ A₄} {v₃₄ : KChainMap B₃ B₄} (h₃₄ : f₄.comp u₃₄ = v₃₄.comp f₃)
    (hu : u₂₄.comp u₁₂ = u₃₄.comp u₁₃) (hv : v₂₄.comp v₁₂ = v₃₄.comp v₁₃) :
    (KComplex.fibMap u₂₄ v₂₄ h₂₄).comp (KComplex.fibMap u₁₂ v₁₂ h₁₂) =
      (KComplex.fibMap u₃₄ v₃₄ h₃₄).comp (KComplex.fibMap u₁₃ v₁₃ h₁₃) := by
  apply KChainMap.ext; intro n; apply LinearMap.ext; intro x
  exact Prod.ext (congrArg (fun g : KChainMap A₁ A₄ ↦ g.f n x.1) hu)
    (congrArg (fun g : KChainMap B₁ B₄ ↦ g.f (n - 1) x.2) hv)

private theorem fibMap_id_eq {A B : KComplex K} {f : KChainMap A B}
    {u : KChainMap A A} {v : KChainMap B B} (h : f.comp u = v.comp f)
    (hu : u = KChainMap.id A) (hv : v = KChainMap.id B) :
    KComplex.fibMap u v h = KChainMap.id (KComplex.fib f) := by
  subst hu; subst hv
  apply KChainMap.ext; intro n; apply LinearMap.ext; intro _; rfl

private theorem fibMap_comp_eq {A₁ B₁ A₂ B₂ A₃ B₃ : KComplex K}
    {f₁ : KChainMap A₁ B₁} {f₂ : KChainMap A₂ B₂} {f₃ : KChainMap A₃ B₃}
    {u₁ : KChainMap A₁ A₂} {v₁ : KChainMap B₁ B₂} (h₁ : f₂.comp u₁ = v₁.comp f₁)
    {u₂ : KChainMap A₂ A₃} {v₂ : KChainMap B₂ B₃} (h₂ : f₃.comp u₂ = v₂.comp f₂)
    {u₃ : KChainMap A₁ A₃} {v₃ : KChainMap B₁ B₃} (h₃ : f₃.comp u₃ = v₃.comp f₁)
    (hu : u₂.comp u₁ = u₃) (hv : v₂.comp v₁ = v₃) :
    (KComplex.fibMap u₂ v₂ h₂).comp (KComplex.fibMap u₁ v₁ h₁) = KComplex.fibMap u₃ v₃ h₃ := by
  subst hu; subst hv
  apply KChainMap.ext; intro n; apply LinearMap.ext; intro _; rfl

/-- A strictly commuting square of presentation morphisms commutes on complexes. -/
theorem Pres.Mor.square {p₁ p₂ p₃ p₄ : Pair K}
    {P₁ : Pres p₁} {P₂ : Pres p₂} {P₃ : Pres p₃} {P₄ : Pres p₄}
    {a₁₂ : p₁.Hom p₂} {a₂₄ : p₂.Hom p₄} {a₁₃ : p₁.Hom p₃} {a₃₄ : p₃.Hom p₄}
    (m₁₂ : P₁.Mor P₂ a₁₂) (m₂₄ : P₂.Mor P₄ a₂₄)
    (m₁₃ : P₁.Mor P₃ a₁₃) (m₃₄ : P₃.Mor P₄ a₃₄)
    (hg : a₂₄.g ≫ a₁₂.g = a₃₄.g ≫ a₁₃.g) (hgV : a₂₄.gV ≫ a₁₂.gV = a₃₄.gV ≫ a₁₃.gV)
    (hw : m₁₂.whole ∘ m₂₄.whole = m₁₃.whole ∘ m₃₄.whole)
    (ho : m₁₂.off ∘ m₂₄.off = m₁₃.off ∘ m₃₄.off) :
    m₂₄.map.comp m₁₂.map = m₃₄.map.comp m₁₃.map :=
  fibMap_square_eq _ _ _ _
    (pullbackChainMap_square a₁₂.hg a₁₃.hg a₂₄.hg a₃₄.hg hg
      P₁.whole P₂.whole P₃.whole P₄.whole m₁₂.whole m₁₂.whole_le
      m₁₃.whole m₁₃.whole_le m₂₄.whole m₂₄.whole_le m₃₄.whole m₃₄.whole_le hw)
    (pullbackChainMap_square a₁₂.hgV a₁₃.hgV a₂₄.hgV a₃₄.hgV hgV
      P₁.off P₂.off P₃.off P₄.off m₁₂.off m₁₂.off_le
      m₁₃.off m₁₃.off_le m₂₄.off m₂₄.off_le m₃₄.off m₃₄.off_le ho)

/-- The identity morphism of a presentation. -/
def Pres.Mor.id (P : Pres p) : P.Mor P (Pair.Hom.id p) where
  whole := _root_.id
  off := _root_.id
  whole_le _ := le_rfl
  off_le _ := le_rfl
  comm := rfl

theorem Pres.Mor.id_map (P : Pres p) : (Pres.Mor.id P).map = KChainMap.id P.complex :=
  fibMap_id_eq _ (refinementMap_id p.sY P.whole) (refinementMap_id p.sV P.off)

/-- Composition of presentation morphisms. -/
def Pres.Mor.comp {P : Pres p} {Q : Pres q} {R : Pres r} {a : p.Hom q} {b : q.Hom r}
    (m : P.Mor Q a) (t : Q.Mor R b) : P.Mor R (a.comp b) where
  whole := m.whole ∘ t.whole
  off := m.off ∘ t.off
  whole_le i := (t.whole_le i).trans (fun _ hx ↦ m.whole_le (t.whole i) hx)
  off_le i := (t.off_le i).trans (fun _ hx ↦ m.off_le (t.off i) hx)
  comm := by
    funext i
    exact (congrFun m.comm (t.off i)).trans (congrArg m.whole (congrFun t.comm i))

theorem Pres.Mor.map_comp {P : Pres p} {Q : Pres q} {R : Pres r} {a : p.Hom q} {b : q.Hom r}
    (m : P.Mor Q a) (t : Q.Mor R b) : t.map.comp m.map = (m.comp t).map :=
  fibMap_comp_eq _ _ _
    (pullbackChainMap_comp b.hg a.hg R.whole Q.whole P.whole
      t.whole t.whole_le m.whole m.whole_le)
    (pullbackChainMap_comp b.hgV a.hgV R.off Q.off P.off
      t.off t.off_le m.off m.off_le)

/-- The common refinement of two presentations of the same pair. -/
def Pres.inter (P Q : Pres p) : Pres p where
  whole := P.whole.interCover Q.whole
  off := P.off.interCover Q.off
  index i := finProdFinEquiv
    (P.index (finProdFinEquiv.symm i).1, Q.index (finProdFinEquiv.symm i).2)
  le i := by
    dsimp only [FinAffineCover.interCover]
    simp only [Equiv.symm_apply_apply]
    exact fun x hx ↦ ⟨P.le _ hx.1, Q.le _ hx.2⟩

/-- The first projection to the common refinement. -/
def Pres.left (P Q : Pres p) : P.Mor (P.inter Q) (Pair.Hom.id p) where
  whole := P.whole.interCoverLeft Q.whole
  off := P.off.interCoverLeft Q.off
  whole_le := P.whole.interCoverLeft_le Q.whole
  off_le := P.off.interCoverLeft_le Q.off
  comm := by
    funext i
    change P.index (finProdFinEquiv.symm i).1 =
      (finProdFinEquiv.symm (finProdFinEquiv
        (P.index (finProdFinEquiv.symm i).1, Q.index (finProdFinEquiv.symm i).2))).1
    exact (congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv
      (P.index (finProdFinEquiv.symm i).1, Q.index (finProdFinEquiv.symm i).2))).symm

/-- The second projection to the common refinement. -/
def Pres.right (P Q : Pres p) : Q.Mor (P.inter Q) (Pair.Hom.id p) where
  whole := P.whole.interCoverRight Q.whole
  off := P.off.interCoverRight Q.off
  whole_le := P.whole.interCoverRight_le Q.whole
  off_le := P.off.interCoverRight_le Q.off
  comm := by
    funext i
    change Q.index (finProdFinEquiv.symm i).2 =
      (finProdFinEquiv.symm (finProdFinEquiv
        (P.index (finProdFinEquiv.symm i).1, Q.index (finProdFinEquiv.symm i).2))).2
    exact (congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv
      (P.index (finProdFinEquiv.symm i).1, Q.index (finProdFinEquiv.symm i).2))).symm

theorem Pres.Mor.refinement_quasiIso {P Q : Pres p} (m : P.Mor Q (Pair.Hom.id p)) :
    m.map.IsQuasiIso :=
  m.quasiIso (refinementMap_isQuasiIso p.sY P.whole Q.whole m.whole m.whole_le)
    (refinementMap_isQuasiIso p.sV P.off Q.off m.off m.off_le)

/-- The product of two presentation morphisms over the same morphism of pairs. -/
def Pres.Mor.inter {P₁ P₂ : Pres p} {Q₁ Q₂ : Pres q} {a : p.Hom q}
    (m₁ : P₁.Mor Q₁ a) (m₂ : P₂.Mor Q₂ a) : (P₁.inter P₂).Mor (Q₁.inter Q₂) a where
  whole i := finProdFinEquiv (m₁.whole (finProdFinEquiv.symm i).1,
    m₂.whole (finProdFinEquiv.symm i).2)
  off i := finProdFinEquiv (m₁.off (finProdFinEquiv.symm i).1,
    m₂.off (finProdFinEquiv.symm i).2)
  whole_le i := by
    dsimp only [Pres.inter, FinAffineCover.interCover]
    simp only [Equiv.symm_apply_apply]
    exact fun x hx ↦ ⟨m₁.whole_le _ hx.1, m₂.whole_le _ hx.2⟩
  off_le i := by
    dsimp only [Pres.inter, FinAffineCover.interCover]
    simp only [Equiv.symm_apply_apply]
    exact fun x hx ↦ ⟨m₁.off_le _ hx.1, m₂.off_le _ hx.2⟩
  comm := by
    funext i
    change finProdFinEquiv
        (P₁.index (finProdFinEquiv.symm (finProdFinEquiv
          (m₁.off (finProdFinEquiv.symm i).1, m₂.off (finProdFinEquiv.symm i).2))).1,
         P₂.index (finProdFinEquiv.symm (finProdFinEquiv
          (m₁.off (finProdFinEquiv.symm i).1, m₂.off (finProdFinEquiv.symm i).2))).2) =
      finProdFinEquiv
        (m₁.whole (finProdFinEquiv.symm (finProdFinEquiv
          (Q₁.index (finProdFinEquiv.symm i).1, Q₂.index (finProdFinEquiv.symm i).2))).1,
         m₂.whole (finProdFinEquiv.symm (finProdFinEquiv
          (Q₁.index (finProdFinEquiv.symm i).1, Q₂.index (finProdFinEquiv.symm i).2))).2)
    simp only [Equiv.symm_apply_apply]
    exact congrArg₂ (fun u v ↦ finProdFinEquiv (u, v))
      (congrFun m₁.comm (finProdFinEquiv.symm i).1)
      (congrFun m₂.comm (finProdFinEquiv.symm i).2)

theorem Pres.Mor.inter_left {P₁ P₂ : Pres p} {Q₁ Q₂ : Pres q} {a : p.Hom q}
    (m₁ : P₁.Mor Q₁ a) (m₂ : P₂.Mor Q₂ a) :
    (m₁.inter m₂).map.comp (P₁.left P₂).map = (Q₁.left Q₂).map.comp m₁.map := by
  apply Pres.Mor.square (P₁.left P₂) (m₁.inter m₂) m₁ (Q₁.left Q₂)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · funext i
    exact congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv
      (m₁.whole (finProdFinEquiv.symm i).1, m₂.whole (finProdFinEquiv.symm i).2))
  · funext i
    exact congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv
      (m₁.off (finProdFinEquiv.symm i).1, m₂.off (finProdFinEquiv.symm i).2))

theorem Pres.Mor.inter_right {P₁ P₂ : Pres p} {Q₁ Q₂ : Pres q} {a : p.Hom q}
    (m₁ : P₁.Mor Q₁ a) (m₂ : P₂.Mor Q₂ a) :
    (m₁.inter m₂).map.comp (P₁.right P₂).map = (Q₁.right Q₂).map.comp m₂.map := by
  apply Pres.Mor.square (P₁.right P₂) (m₁.inter m₂) m₂ (Q₁.right Q₂)
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · funext i
    exact congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv
      (m₁.whole (finProdFinEquiv.symm i).1, m₂.whole (finProdFinEquiv.symm i).2))
  · funext i
    exact congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv
      (m₁.off (finProdFinEquiv.symm i).1, m₂.off (finProdFinEquiv.symm i).2))

end Presentations

section Canonical

attribute [local semireducible] H_dR_support H_dR_support_equiv supportCoverIso
attribute [local semireducible] instAddCommGroupH_dR_support instModuleH_dR_support

variable {K : Type} [CommRing K] {p q r : Pair K}

/-- The presentation chosen in the definition of canonical supported cohomology. -/
def Pres.canonical (p : Pair K) (hY : Nonempty (FinAffineCover p.Y))
    (hV : Nonempty (FinAffineCover p.V)) : Pres p where
  whole := Classical.choice hY
  off := (FinAffineCover.exists_refining_preimage hV p.j (Classical.choice hY)).choose
  index := (FinAffineCover.exists_refining_preimage hV p.j (Classical.choice hY)).choose_spec.choose
  le := (FinAffineCover.exists_refining_preimage hV p.j
    (Classical.choice hY)).choose_spec.choose_spec

/-- The canonical comparison of a presentation. -/
def Pres.equiv (P : Pres p) (hY : Nonempty (FinAffineCover p.Y))
    (hV : Nonempty (FinAffineCover p.V)) (n : ℤ) :
    P.complex.H n ≃ₗ[K] H_dR_support p.hj hY hV n :=
  H_dR_support_equiv p.hj hY hV P.whole P.off P.index P.le n

theorem Pres.right_equiv (P : Pres p) (hY : Nonempty (FinAffineCover p.Y))
    (hV : Nonempty (FinAffineCover p.V)) (n : ℤ) (z : P.complex.H n) :
    (P.right (Pres.canonical p hY hV)).map.mapH n (P.equiv hY hV n z) =
      (P.left (Pres.canonical p hY hV)).map.mapH n z :=
  ((P.right (Pres.canonical p hY hV)).refinement_quasiIso.equiv n).apply_symm_apply
    ((P.left (Pres.canonical p hY hV)).map.mapH n z)

private theorem mapH_sq_apply {A B C D : KComplex K}
    {f : KChainMap A B} {g : KChainMap B D} {u : KChainMap A C} {v : KChainMap C D}
    (h : g.comp f = v.comp u) (n : ℤ) (x : A.H n) :
    g.mapH n (f.mapH n x) = v.mapH n (u.mapH n x) :=
  ((LinearMap.comp_apply _ _ x).symm.trans
    ((LinearMap.congr_fun (KChainMap.mapH_comp g f n) x).symm.trans
      ((LinearMap.congr_fun (congrArg (fun φ ↦ φ.mapH n) h) x).trans
        (LinearMap.congr_fun (KChainMap.mapH_comp v u n) x)))).trans
    (LinearMap.comp_apply _ _ x)

private theorem mapH_id_apply {A B C : KComplex K}
    {f : KChainMap A B} {g : KChainMap B C} {u : KChainMap A C} {i : KChainMap A A}
    (h : g.comp f = u.comp i) (hi : i = KChainMap.id A) (n : ℤ) (x : A.H n) :
    g.mapH n (f.mapH n x) = u.mapH n x := by
  subst hi
  exact (mapH_sq_apply h n x).trans (congrArg (u.mapH n)
    ((LinearMap.congr_fun (KChainMap.mapH_id A n) x)))

private theorem equiv_map_abstract {AP AQ AC API AQI : Type*}
    (m : AP → AQ) (lP : AP → API) (rP : AC → API)
    (lQ : AQ → AQI) (rQ : AC → AQI) (mI : API → AQI)
    (eP : AP → AC) (eQ : AQ → AC)
    (hrQ_inj : Function.Injective rQ)
    (hP : ∀ z, rP (eP z) = lP z) (hQ : ∀ y, rQ (eQ y) = lQ y)
    (hR : ∀ w, mI (rP w) = rQ w) (hL : ∀ z, mI (lP z) = lQ (m z)) (z : AP) :
    eQ (m z) = eP z :=
  hrQ_inj ((hQ (m z)).trans ((hL z).symm.trans ((congrArg mI (hP z).symm).trans (hR (eP z)))))

/-- Refinement of presentations does not change the canonical class. -/
theorem Pres.Mor.equiv_map {P Q : Pres p} (m : P.Mor Q (Pair.Hom.id p))
    (hY : Nonempty (FinAffineCover p.Y)) (hV : Nonempty (FinAffineCover p.V))
    (n : ℤ) (z : P.complex.H n) :
    Q.equiv hY hV n (m.map.mapH n z) = P.equiv hY hV n z :=
  equiv_map_abstract
    (m.map.mapH n)
    ((P.left (Pres.canonical p hY hV)).map.mapH n)
    ((P.right (Pres.canonical p hY hV)).map.mapH n)
    ((Q.left (Pres.canonical p hY hV)).map.mapH n)
    ((Q.right (Pres.canonical p hY hV)).map.mapH n)
    ((m.inter (Pres.Mor.id (Pres.canonical p hY hV))).map.mapH n)
    (P.equiv hY hV n) (Q.equiv hY hV n)
    ((Q.right (Pres.canonical p hY hV)).refinement_quasiIso n).1
    (P.right_equiv hY hV n) (Q.right_equiv hY hV n)
    (fun w ↦ mapH_id_apply (m.inter_right (Pres.Mor.id (Pres.canonical p hY hV)))
      (Pres.Mor.id_map _) n w)
    (fun x ↦ mapH_sq_apply (m.inter_left (Pres.Mor.id (Pres.canonical p hY hV))) n x)
    z

end Canonical

section Canonical2

variable {K : Type} [CommRing K] {p q r : Pair K}

/-- The map of canonical supported cohomology computed by a presentation morphism. -/
def Pres.Mor.can {P : Pres p} {Q : Pres q} {a : p.Hom q} (m : P.Mor Q a)
    (hY : Nonempty (FinAffineCover p.Y)) (hV : Nonempty (FinAffineCover p.V))
    (hY' : Nonempty (FinAffineCover q.Y)) (hV' : Nonempty (FinAffineCover q.V)) (n : ℤ)
    (z : H_dR_support p.hj hY hV n) : H_dR_support q.hj hY' hV' n :=
  Q.equiv hY' hV' n (m.map.mapH n ((P.equiv hY hV n).symm z))

private theorem pres_equiv_unbundled_heq
    {Y V : Scheme} [Y.IsSeparated] [V.IsSeparated]
    {sY : Y ⟶ Spec (CommRingCat.of K)} {sV : V ⟶ Spec (CommRingCat.of K)}
    {j : V ⟶ Y} (hj : j ≫ sY = sV)
    (CX : FinAffineCover Y) (CU : FinAffineCover V)
    (ρ : Fin CU.m → Fin CX.m) (hρ : ∀ i, CU.open_ i ≤ j ⁻¹ᵁ CX.open_ (ρ i))
    (hY : Nonempty (FinAffineCover Y)) (hV : Nonempty (FinAffineCover V))
    {n₁ n₂ : ℤ} (hn : n₁ = n₂)
    {p : Pair K} (hp : p = ⟨Y, V, sY, sV, j, hj⟩)
    (hYp : Nonempty (FinAffineCover p.Y)) (hVp : Nonempty (FinAffineCover p.V))
    {P : Pres p} (hP : HEq P (⟨CX, CU, ρ, hρ⟩ : Pres ⟨Y, V, sY, sV, j, hj⟩)) :
    HEq (H_dR_support_equiv hj hY hV CX CU ρ hρ n₁)
        (P.equiv hYp hVp n₂) := by
  subst hn; subst hp; cases hP
  cases Subsingleton.elim hY hYp
  cases Subsingleton.elim hV hVp
  exact HEq.rfl

private theorem Pres.Mor.can_def {P : Pres p} {Q : Pres q} {a : p.Hom q} (m : P.Mor Q a)
    (hY : Nonempty (FinAffineCover p.Y)) (hV : Nonempty (FinAffineCover p.V))
    (hY' : Nonempty (FinAffineCover q.Y)) (hV' : Nonempty (FinAffineCover q.V)) (n : ℤ)
    (z : H_dR_support p.hj hY hV n) :
    m.can hY hV hY' hV' n z = Q.equiv hY' hV' n (m.map.mapH n ((P.equiv hY hV n).symm z)) := rfl

theorem Pres.Mor.can_equiv {P : Pres p} {Q : Pres q} {a : p.Hom q} (m : P.Mor Q a)
    (hY : Nonempty (FinAffineCover p.Y)) (hV : Nonempty (FinAffineCover p.V))
    (hY' : Nonempty (FinAffineCover q.Y)) (hV' : Nonempty (FinAffineCover q.V)) (n : ℤ)
    (z : P.complex.H n) :
    m.can hY hV hY' hV' n (P.equiv hY hV n z) = Q.equiv hY' hV' n (m.map.mapH n z) := by
  unfold Pres.Mor.can
  rw [LinearEquiv.symm_apply_apply]

private theorem can_eq_abstract {A₁ A₂ AI B₁ B₂ BI HA HB : Type*}
    (eA₁ : A₁ ≃ HA) (eA₂ : A₂ ≃ HA) (eAI : AI ≃ HA)
    (eB₁ : B₁ → HB) (eB₂ : B₂ → HB) (eBI : BI → HB)
    (lA : A₁ → AI) (rA : A₂ → AI) (lB : B₁ → BI) (rB : B₂ → BI)
    (f₁ : A₁ → B₁) (f₂ : A₂ → B₂) (fI : AI → BI)
    (hlA : ∀ x, eAI (lA x) = eA₁ x) (hrA : ∀ x, eAI (rA x) = eA₂ x)
    (hlB : ∀ x, eBI (lB x) = eB₁ x) (hrB : ∀ x, eBI (rB x) = eB₂ x)
    (hsqL : ∀ x, fI (lA x) = lB (f₁ x)) (hsqR : ∀ x, fI (rA x) = rB (f₂ x)) (z : HA) :
    eB₁ (f₁ (eA₁.symm z)) = eB₂ (f₂ (eA₂.symm z)) := by
  have hz : lA (eA₁.symm z) = rA (eA₂.symm z) :=
    eAI.injective ((hlA _).trans ((eA₁.apply_symm_apply z).trans
      ((eA₂.apply_symm_apply z).symm.trans (hrA _).symm)))
  exact (hlB _).symm.trans ((congrArg eBI ((hsqL _).symm.trans ((congrArg fI hz).trans (hsqR _)))).trans (hrB _))

/-- The canonical map does not depend on the presentation morphism. -/
theorem Pres.Mor.can_eq {P₁ P₂ : Pres p} {Q₁ Q₂ : Pres q} {a : p.Hom q}
    (m₁ : P₁.Mor Q₁ a) (m₂ : P₂.Mor Q₂ a)
    (hY : Nonempty (FinAffineCover p.Y)) (hV : Nonempty (FinAffineCover p.V))
    (hY' : Nonempty (FinAffineCover q.Y)) (hV' : Nonempty (FinAffineCover q.V)) (n : ℤ)
    (z : H_dR_support p.hj hY hV n) :
    m₁.can hY hV hY' hV' n z = m₂.can hY hV hY' hV' n z :=
  can_eq_abstract
    (P₁.equiv hY hV n).toEquiv (P₂.equiv hY hV n).toEquiv ((P₁.inter P₂).equiv hY hV n).toEquiv
    (Q₁.equiv hY' hV' n) (Q₂.equiv hY' hV' n) ((Q₁.inter Q₂).equiv hY' hV' n)
    ((P₁.left P₂).map.mapH n) ((P₁.right P₂).map.mapH n)
    ((Q₁.left Q₂).map.mapH n) ((Q₁.right Q₂).map.mapH n)
    (m₁.map.mapH n) (m₂.map.mapH n) ((m₁.inter m₂).map.mapH n)
    ((P₁.left P₂).equiv_map hY hV n) ((P₁.right P₂).equiv_map hY hV n)
    ((Q₁.left Q₂).equiv_map hY' hV' n) ((Q₁.right Q₂).equiv_map hY' hV' n)
    (mapH_sq_apply (m₁.inter_left m₂) n) (mapH_sq_apply (m₁.inter_right m₂) n) z

/-- Independence also holds across propositionally equal morphisms of pairs. -/
theorem Pres.Mor.can_eq_of_eq {P₁ P₂ : Pres p} {Q₁ Q₂ : Pres q} {a b : p.Hom q}
    (m₁ : P₁.Mor Q₁ a) (m₂ : P₂.Mor Q₂ b) (hg : a.g = b.g) (hgV : a.gV = b.gV)
    (hY : Nonempty (FinAffineCover p.Y)) (hV : Nonempty (FinAffineCover p.V))
    (hY' : Nonempty (FinAffineCover q.Y)) (hV' : Nonempty (FinAffineCover q.V)) (n : ℤ)
    (z : H_dR_support p.hj hY hV n) :
    m₁.can hY hV hY' hV' n z = m₂.can hY hV hY' hV' n z := by
  obtain rfl : a = b := Pair.Hom.ext' a b hg hgV
  exact m₁.can_eq m₂ hY hV hY' hV' n z

theorem Pres.Mor.can_comp {P : Pres p} {Q : Pres q} {R : Pres r} {a : p.Hom q} {b : q.Hom r}
    (m : P.Mor Q a) (t : Q.Mor R b)
    (hY : Nonempty (FinAffineCover p.Y)) (hV : Nonempty (FinAffineCover p.V))
    (hY' : Nonempty (FinAffineCover q.Y)) (hV' : Nonempty (FinAffineCover q.V))
    (hY'' : Nonempty (FinAffineCover r.Y)) (hV'' : Nonempty (FinAffineCover r.V)) (n : ℤ)
    (z : H_dR_support p.hj hY hV n) :
    (m.comp t).can hY hV hY'' hV'' n z =
      t.can hY' hV' hY'' hV'' n (m.can hY hV hY' hV' n z) := by
  unfold Pres.Mor.can
  rw [LinearEquiv.symm_apply_apply, ← m.map_comp t, KChainMap.mapH_comp]
  rfl

theorem Pres.Mor.refinement_can {P Q : Pres p} (m : P.Mor Q (Pair.Hom.id p))
    (hY : Nonempty (FinAffineCover p.Y)) (hV : Nonempty (FinAffineCover p.V)) (n : ℤ)
    (z : H_dR_support p.hj hY hV n) : m.can hY hV hY hV n z = z := by
  unfold Pres.Mor.can
  rw [m.equiv_map, LinearEquiv.apply_symm_apply]

end Canonical2

section IsoPullback

variable {K : Type} [CommRing K] {p q : Pair K}

/-- An isomorphism of pairs, oriented as a pullback morphism. -/
structure Pair.Iso (p q : Pair K) where
  eY : q.Y ≅ p.Y
  eV : q.V ≅ p.V
  hY : eY.hom ≫ p.sY = q.sY
  hV : eV.hom ≫ p.sV = q.sV
  sq : q.j ≫ eY.hom = eV.hom ≫ p.j

/-- The underlying morphism of pairs. -/
def Pair.Iso.hom (e : p.Iso q) : p.Hom q where
  g := e.eY.hom
  gV := e.eV.hom
  hg := e.hY
  hgV := e.hV
  sq := e.sq

/-- Pull a presentation back along an isomorphism of pairs. -/
def Pres.pull (P : Pres p) (e : p.Iso q) : Pres q where
  whole := regularImmersionCoverPullbackIso e.eY P.whole
  off := regularImmersionCoverPullbackIso e.eV P.off
  index := P.index
  le i := by
    intro x hx
    change e.eY.hom (q.j x) ∈ P.whole.open_ (P.index i)
    have h : e.eY.hom (q.j x) = p.j (e.eV.hom x) := by
      rw [← Scheme.Hom.comp_apply, e.sq, Scheme.Hom.comp_apply]
    rw [h]
    exact P.le i hx

/-- The tautological morphism to the pulled-back presentation. -/
def Pres.pullMor (P : Pres p) (e : p.Iso q) : P.Mor (P.pull e) e.hom where
  whole := id
  off := id
  whole_le _ := le_rfl
  off_le _ := le_rfl
  comm := rfl

theorem Pres.pullMor_quasiIso (P : Pres p) (e : p.Iso q) : (P.pullMor e).map.IsQuasiIso :=
  (P.pullMor e).quasiIso
    (regularImmersionCoverPullbackIso_isQuasiIso e.eY e.hY P.whole)
    (regularImmersionCoverPullbackIso_isQuasiIso e.eV e.hV P.off)

/-- Transport a presentation morphism along isomorphisms of its two pairs. -/
def Pres.Mor.pull {p' q' : Pair K} {P : Pres p} {Q : Pres q} {a : p.Hom q}
    (m : P.Mor Q a) (e : p.Iso p') (e' : q.Iso q') (a' : p'.Hom q')
    (hg : a'.g ≫ e.eY.hom = e'.eY.hom ≫ a.g)
    (hgV : a'.gV ≫ e.eV.hom = e'.eV.hom ≫ a.gV) :
    (P.pull e).Mor (Q.pull e') a' where
  whole := m.whole
  off := m.off
  whole_le i := by
    intro x hx
    change e.eY.hom (a'.g x) ∈ P.whole.open_ (m.whole i)
    have h : e.eY.hom (a'.g x) = a.g (e'.eY.hom x) := by
      rw [← Scheme.Hom.comp_apply, hg, Scheme.Hom.comp_apply]
    rw [h]
    exact m.whole_le i hx
  off_le i := by
    intro x hx
    change e.eV.hom (a'.gV x) ∈ P.off.open_ (m.off i)
    have h : e.eV.hom (a'.gV x) = a.gV (e'.eV.hom x) := by
      rw [← Scheme.Hom.comp_apply, hgV, Scheme.Hom.comp_apply]
    rw [h]
    exact m.off_le i hx
  comm := m.comm

end IsoPullback

section Squares

variable {K : Type} [CommRing K]

/-- A commuting square of pairs, in the orientation of `KChainSquare`. -/
structure GSq (K : Type) [CommRing K] where
  pA : Pair K
  pB : Pair K
  pC : Pair K
  pD : Pair K
  f : pA.Hom pB
  g : pA.Hom pC
  h : pB.Hom pD
  k : pC.Hom pD
  comm_g : h.g ≫ f.g = k.g ≫ g.g
  comm_gV : h.gV ≫ f.gV = k.gV ≫ g.gV

/-- Strictly compatible covers of a square of pairs. -/
structure GSq.Cov (G : GSq K) where
  A : Pres G.pA
  B : Pres G.pB
  C : Pres G.pC
  D : Pres G.pD
  f : A.Mor B G.f
  g : A.Mor C G.g
  h : B.Mor D G.h
  k : C.Mor D G.k
  idx_whole : f.whole ∘ h.whole = g.whole ∘ k.whole
  idx_off : f.off ∘ h.off = g.off ∘ k.off

variable {G G' : GSq K}

/-- The supported square of a covered square of pairs. -/
abbrev GSq.Cov.chain (S : G.Cov) : KChainSquare K where
  A := S.A.complex
  B := S.B.complex
  C := S.C.complex
  D := S.D.complex
  f := S.f.map
  k := S.k.map
  g := S.g.map
  h := S.h.map
  comm := Pres.Mor.square S.g S.k S.f S.h G.comm_g.symm G.comm_gV.symm
    S.idx_whole.symm S.idx_off.symm

theorem interIndex_comp {m₁ m₂ n₁ n₂ k₁ k₂ : ℕ}
    (u₁ : Fin n₁ → Fin m₁) (u₂ : Fin n₂ → Fin m₂)
    (v₁ : Fin k₁ → Fin n₁) (v₂ : Fin k₂ → Fin n₂) :
    (fun i : Fin (n₁ * n₂) ↦ finProdFinEquiv
        (u₁ (finProdFinEquiv.symm i).1, u₂ (finProdFinEquiv.symm i).2)) ∘
      (fun i : Fin (k₁ * k₂) ↦ finProdFinEquiv
        (v₁ (finProdFinEquiv.symm i).1, v₂ (finProdFinEquiv.symm i).2)) =
    fun i ↦ finProdFinEquiv
      ((u₁ ∘ v₁) (finProdFinEquiv.symm i).1, (u₂ ∘ v₂) (finProdFinEquiv.symm i).2) := by
  funext i
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

theorem interIndex_square {m₁ m₂ n₁ n₂ n₁' n₂' k₁ k₂ : ℕ}
    (u₁ : Fin n₁ → Fin m₁) (u₂ : Fin n₂ → Fin m₂)
    (v₁ : Fin k₁ → Fin n₁) (v₂ : Fin k₂ → Fin n₂)
    (u₁' : Fin n₁' → Fin m₁) (u₂' : Fin n₂' → Fin m₂)
    (v₁' : Fin k₁ → Fin n₁') (v₂' : Fin k₂ → Fin n₂')
    (h₁ : u₁ ∘ v₁ = u₁' ∘ v₁') (h₂ : u₂ ∘ v₂ = u₂' ∘ v₂') :
    (fun i : Fin (n₁ * n₂) ↦ finProdFinEquiv
        (u₁ (finProdFinEquiv.symm i).1, u₂ (finProdFinEquiv.symm i).2)) ∘
      (fun i : Fin (k₁ * k₂) ↦ finProdFinEquiv
        (v₁ (finProdFinEquiv.symm i).1, v₂ (finProdFinEquiv.symm i).2)) =
    (fun i : Fin (n₁' * n₂') ↦ finProdFinEquiv
        (u₁' (finProdFinEquiv.symm i).1, u₂' (finProdFinEquiv.symm i).2)) ∘
      (fun i : Fin (k₁ * k₂) ↦ finProdFinEquiv
        (v₁' (finProdFinEquiv.symm i).1, v₂' (finProdFinEquiv.symm i).2)) := by
  rw [interIndex_comp, interIndex_comp, h₁, h₂]

/-- The common refinement of two coverings of the same square. -/
abbrev GSq.Cov.inter (S T : G.Cov) : G.Cov where
  A := S.A.inter T.A
  B := S.B.inter T.B
  C := S.C.inter T.C
  D := S.D.inter T.D
  f := S.f.inter T.f
  g := S.g.inter T.g
  h := S.h.inter T.h
  k := S.k.inter T.k
  idx_whole := interIndex_square S.f.whole T.f.whole S.h.whole T.h.whole
    S.g.whole T.g.whole S.k.whole T.k.whole S.idx_whole T.idx_whole
  idx_off := interIndex_square S.f.off T.f.off S.h.off T.h.off
    S.g.off T.g.off S.k.off T.k.off S.idx_off T.idx_off

/-- The first projection to the common refinement, as a map of squares. -/
def GSq.Cov.leftMap (S T : G.Cov) : S.chain.Map (S.inter T).chain where
  a := (S.A.left T.A).map
  b := (S.B.left T.B).map
  c := (S.C.left T.C).map
  d := (S.D.left T.D).map
  comm_f := (S.f.inter_left T.f).symm
  comm_k := (S.k.inter_left T.k).symm
  comm_g := (S.g.inter_left T.g).symm
  comm_h := (S.h.inter_left T.h).symm

/-- The second projection to the common refinement, as a map of squares. -/
def GSq.Cov.rightMap (S T : G.Cov) : T.chain.Map (S.inter T).chain where
  a := (S.A.right T.A).map
  b := (S.B.right T.B).map
  c := (S.C.right T.C).map
  d := (S.D.right T.D).map
  comm_f := (S.f.inter_right T.f).symm
  comm_k := (S.k.inter_right T.k).symm
  comm_g := (S.g.inter_right T.g).symm
  comm_h := (S.h.inter_right T.h).symm

/-- An isomorphism of squares of pairs. -/
structure GSq.Iso (G G' : GSq K) where
  A : G.pA.Iso G'.pA
  B : G.pB.Iso G'.pB
  C : G.pC.Iso G'.pC
  D : G.pD.Iso G'.pD
  hf : G'.f.g ≫ A.eY.hom = B.eY.hom ≫ G.f.g
  hfV : G'.f.gV ≫ A.eV.hom = B.eV.hom ≫ G.f.gV
  hg : G'.g.g ≫ A.eY.hom = C.eY.hom ≫ G.g.g
  hgV : G'.g.gV ≫ A.eV.hom = C.eV.hom ≫ G.g.gV
  hh : G'.h.g ≫ B.eY.hom = D.eY.hom ≫ G.h.g
  hhV : G'.h.gV ≫ B.eV.hom = D.eV.hom ≫ G.h.gV
  hk : G'.k.g ≫ C.eY.hom = D.eY.hom ≫ G.k.g
  hkV : G'.k.gV ≫ C.eV.hom = D.eV.hom ≫ G.k.gV

/-- Pull a covering back along an isomorphism of squares. -/
abbrev GSq.Cov.pull (S : G.Cov) (e : G.Iso G') : G'.Cov where
  A := S.A.pull e.A
  B := S.B.pull e.B
  C := S.C.pull e.C
  D := S.D.pull e.D
  f := S.f.pull e.A e.B G'.f e.hf e.hfV
  g := S.g.pull e.A e.C G'.g e.hg e.hgV
  h := S.h.pull e.B e.D G'.h e.hh e.hhV
  k := S.k.pull e.C e.D G'.k e.hk e.hkV
  idx_whole := S.idx_whole
  idx_off := S.idx_off

/-- The tautological map to the pulled-back square. -/
def GSq.Cov.pullMap (S : G.Cov) (e : G.Iso G') : S.chain.Map (S.pull e).chain where
  a := (S.A.pullMor e.A).map
  b := (S.B.pullMor e.B).map
  c := (S.C.pullMor e.C).map
  d := (S.D.pullMor e.D).map
  comm_f := Pres.Mor.square S.f (S.B.pullMor e.B) (S.A.pullMor e.A)
    (S.f.pull e.A e.B G'.f e.hf e.hfV) e.hf.symm e.hfV.symm rfl rfl
  comm_k := Pres.Mor.square S.k (S.D.pullMor e.D) (S.C.pullMor e.C)
    (S.k.pull e.C e.D G'.k e.hk e.hkV) e.hk.symm e.hkV.symm rfl rfl
  comm_g := Pres.Mor.square S.g (S.C.pullMor e.C) (S.A.pullMor e.A)
    (S.g.pull e.A e.C G'.g e.hg e.hgV) e.hg.symm e.hgV.symm rfl rfl
  comm_h := Pres.Mor.square S.h (S.D.pullMor e.D) (S.B.pullMor e.B)
    (S.h.pull e.B e.D G'.h e.hh e.hhV) e.hh.symm e.hhV.symm rfl rfl

theorem comparison_of_source {S T : KChainSquare K} (j : S.Map T)
    (ha : j.a.IsQuasiIso) (hb : j.b.IsQuasiIso)
    (hc : j.c.IsQuasiIso) (hd : j.d.IsQuasiIso)
    (hS : S.comparison.IsQuasiIso) : T.comparison.IsQuasiIso := by
  apply KChainMap.isQuasiIso_of_comp_right (f := j.topFiberMap)
    (hf := KComplex.fibMap_isQuasiIso _ _ _ ha hb)
  rw [← j.comparison_comm]
  exact (KComplex.fibMap_isQuasiIso _ _ _ hc hd).comp hS

/-- Excision is independent of the covering and invariant under isomorphism. -/
theorem GSq.Cov.comparison_pull (S : G.Cov) (T : G'.Cov) (e : G.Iso G')
    (hS : S.chain.comparison.IsQuasiIso) : T.chain.comparison.IsQuasiIso := by
  have hU : (S.pull e).chain.comparison.IsQuasiIso :=
    comparison_of_source (S.pullMap e) (S.A.pullMor_quasiIso e.A) (S.B.pullMor_quasiIso e.B)
      (S.C.pullMor_quasiIso e.C) (S.D.pullMor_quasiIso e.D) hS
  have hI : (T.inter (S.pull e)).chain.comparison.IsQuasiIso :=
    comparison_of_source (T.rightMap (S.pull e))
      (T.A.right (S.pull e).A).refinement_quasiIso (T.B.right (S.pull e).B).refinement_quasiIso
      (T.C.right (S.pull e).C).refinement_quasiIso (T.D.right (S.pull e).D).refinement_quasiIso hU
  exact (T.leftMap (S.pull e)).comparison_isQuasiIso_of_target
    (T.A.left (S.pull e).A).refinement_quasiIso (T.B.left (S.pull e).B).refinement_quasiIso
    (T.C.left (S.pull e).C).refinement_quasiIso (T.D.left (S.pull e).D).refinement_quasiIso hI

private theorem mv_pull_square_core
    {SS SU SI ST : KChainSquare K}
    (j₁ : SS.Map SU) (j₂ : SU.Map SI) (j₃ : ST.Map SI)
    (hS : SS.comparison.IsQuasiIso) (hU : SU.comparison.IsQuasiIso)
    (hI : SI.comparison.IsQuasiIso) (hT : ST.comparison.IsQuasiIso)
    (n : ℤ)
    {pA : KChainMap SS.A SU.A} {pD : KChainMap SS.D SU.D}
    {rA : KChainMap SU.A SI.A} {rD : KChainMap SU.D SI.D}
    {lA : KChainMap ST.A SI.A} {lD : KChainMap ST.D SI.D}
    (hpA : pA = j₁.a) (hpD : pD = j₁.d)
    (hrA : rA = j₂.a) (hrD : rD = j₂.d)
    (hlA : lA = j₃.a) (hlD : lD = j₃.d)
    {HA' HD HD' : Type}
    (eAU : SU.A.H (n + 1) → HA') (eDU : SU.D.H n → HD')
    (eAI : SI.A.H (n + 1) → HA') (eDI : SI.D.H n ≃ HD')
    (eAT : ST.A.H (n + 1) → HA') (eDT : ST.D.H n ≃ HD') (eDS_inv : HD → SS.D.H n)
    (h_lA : ∀ a, eAI (lA.mapH (n + 1) a) = eAT a)
    (h_rA : ∀ a, eAI (rA.mapH (n + 1) a) = eAU a)
    (h_lD : ∀ d, eDI (lD.mapH n d) = eDT d)
    (h_rD : ∀ d, eDI (rD.mapH n d) = eDU d)
    (x : HD) :
    eAT (mayerVietorisConnecting ST hT n (eDT.symm (eDU (pD.mapH n (eDS_inv x))))) =
    eAU (pA.mapH (n + 1) (mayerVietorisConnecting SS hS n (eDS_inv x))) := by
  subst hpA; subst hpD; subst hrA; subst hrD; subst hlA; subst hlD
  have h₁ := QcrGysinBTMVSource.mayerVietorisConnecting_natural j₁ hS hU n (eDS_inv x)
  have h₂ := QcrGysinBTMVSource.mayerVietorisConnecting_natural j₂ hU hI n (j₁.d.mapH n (eDS_inv x))
  have h₃ := QcrGysinBTMVSource.mayerVietorisConnecting_natural j₃ hT hI n
    (eDT.symm (eDU (j₁.d.mapH n (eDS_inv x))))
  have hwy : j₃.d.mapH n (eDT.symm (eDU (j₁.d.mapH n (eDS_inv x)))) =
      j₂.d.mapH n (j₁.d.mapH n (eDS_inv x)) :=
    eDI.injective ((h_lD _).trans ((eDT.apply_symm_apply _).trans (h_rD _).symm))
  exact (h_lA _).symm.trans ((congrArg eAI (h₃.trans ((congrArg (mayerVietorisConnecting SI hI n) hwy).trans h₂.symm))).trans
    ((h_rA _).trans (congrArg eAU h₁.symm)))

open QcrGysinBTMVSource in
/-- The canonical Mayer–Vietoris boundary is independent of the covering and
commutes with pullback along an isomorphism of squares. -/
theorem GSq.Cov.mv_pull (S : G.Cov) (T : G'.Cov) (e : G.Iso G')
    (hS : S.chain.comparison.IsQuasiIso) (hT : T.chain.comparison.IsQuasiIso)
    (hAY : Nonempty (FinAffineCover G.pA.Y)) (hAV : Nonempty (FinAffineCover G.pA.V))
    (hDY : Nonempty (FinAffineCover G.pD.Y)) (hDV : Nonempty (FinAffineCover G.pD.V))
    (hAY' : Nonempty (FinAffineCover G'.pA.Y)) (hAV' : Nonempty (FinAffineCover G'.pA.V))
    (hDY' : Nonempty (FinAffineCover G'.pD.Y)) (hDV' : Nonempty (FinAffineCover G'.pD.V))
    (n : ℤ) (x : H_dR_support G.pD.hj hDY hDV n) :
    T.A.equiv hAY' hAV' (n + 1) (mayerVietorisConnecting T.chain hT n
      ((T.D.equiv hDY' hDV' n).symm ((S.D.pullMor e.D).can hDY hDV hDY' hDV' n x))) =
    (S.A.pullMor e.A).can hAY hAV hAY' hAV' (n + 1)
      (S.A.equiv hAY hAV (n + 1) (mayerVietorisConnecting S.chain hS n
        ((S.D.equiv hDY hDV n).symm x))) := by
  have hU : (S.pull e).chain.comparison.IsQuasiIso :=
    comparison_of_source (S.pullMap e) (S.A.pullMor_quasiIso e.A) (S.B.pullMor_quasiIso e.B)
      (S.C.pullMor_quasiIso e.C) (S.D.pullMor_quasiIso e.D) hS
  have hI : (T.inter (S.pull e)).chain.comparison.IsQuasiIso :=
    comparison_of_source (T.rightMap (S.pull e))
      (T.A.right (S.pull e).A).refinement_quasiIso (T.B.right (S.pull e).B).refinement_quasiIso
      (T.C.right (S.pull e).C).refinement_quasiIso (T.D.right (S.pull e).D).refinement_quasiIso hU
  refine Eq.trans ?_ ((S.A.pullMor e.A).can_equiv hAY hAV hAY' hAV' (n + 1) _).symm
  rw [Pres.Mor.can_def]
  exact mv_pull_square_core
    (S.pullMap e) (T.rightMap (S.pull e)) (T.leftMap (S.pull e))
    hS hU hI hT n
    (pA := (S.A.pullMor e.A).map) (pD := (S.D.pullMor e.D).map)
    (rA := (T.A.right (S.A.pull e.A)).map) (rD := (T.D.right (S.D.pull e.D)).map)
    (lA := (T.A.left (S.A.pull e.A)).map) (lD := (T.D.left (S.D.pull e.D)).map)
    rfl rfl rfl rfl rfl rfl
    ((S.A.pull e.A).equiv hAY' hAV' (n + 1)) ((S.D.pull e.D).equiv hDY' hDV' n)
    ((T.A.inter (S.A.pull e.A)).equiv hAY' hAV' (n + 1))
    ((T.D.inter (S.D.pull e.D)).equiv hDY' hDV' n).toEquiv
    (T.A.equiv hAY' hAV' (n + 1))
    (T.D.equiv hDY' hDV' n).toEquiv
    (S.D.equiv hDY hDV n).symm
    ((T.A.left (S.A.pull e.A)).equiv_map hAY' hAV' (n + 1))
    ((T.A.right (S.A.pull e.A)).equiv_map hAY' hAV' (n + 1))
    ((T.D.left (S.D.pull e.D)).equiv_map hDY' hDV' n)
    ((T.D.right (S.D.pull e.D)).equiv_map hDY' hDV' n)
    x

end Squares

section LibraryMaps

attribute [local semireducible] H_dR_support_equiv

variable {K : Type} [CommRing K]

/-- The pair of a morphism over the base. -/
abbrev Pair.mk' {Y V : Scheme} [Y.IsSeparated] [V.IsSeparated]
    {sY : Y ⟶ Spec (CommRingCat.of K)} {sV : V ⟶ Spec (CommRingCat.of K)}
    {j : V ⟶ Y} (hj : j ≫ sY = sV) : Pair K := ⟨Y, V, sY, sV, j, hj⟩

/-- The library pullback isomorphism is the canonical map of an isomorphism of pairs. -/
theorem iso_eq_can {X₁ X₂ U₁ U₂ : Scheme}
    [X₁.IsSeparated] [X₂.IsSeparated] [U₁.IsSeparated] [U₂.IsSeparated]
    {sX₁ : X₁ ⟶ Spec (CommRingCat.of K)} {sX₂ : X₂ ⟶ Spec (CommRingCat.of K)}
    {sU₁ : U₁ ⟶ Spec (CommRingCat.of K)} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K)}
    {j₁ : U₁ ⟶ X₁} {j₂ : U₂ ⟶ X₂} (hj₁ : j₁ ≫ sX₁ = sU₁) (hj₂ : j₂ ≫ sX₂ = sU₂)
    (eX : X₁ ≅ X₂) (eU : U₁ ≅ U₂) (heX : eX.hom ≫ sX₂ = sX₁) (heU : eU.hom ≫ sU₂ = sU₁)
    (hsq : eU.hom ≫ j₂ = j₁ ≫ eX.hom)
    (hX₁ : Nonempty (FinAffineCover X₁)) (hX₂ : Nonempty (FinAffineCover X₂))
    (hU₁ : Nonempty (FinAffineCover U₁)) (hU₂ : Nonempty (FinAffineCover U₂)) (n : ℤ)
    (z : H_dR_support hj₂ hX₂ hU₂ n) :
    H_dR_support_iso hj₁ hj₂ eX eU heX heU hsq hX₁ hX₂ hU₁ hU₂ n z =
      ((Pres.canonical (Pair.mk' hj₂) hX₂ hU₂).pullMor
        (⟨eX, eU, heX, heU, hsq.symm⟩ : (Pair.mk' hj₂).Iso (Pair.mk' hj₁))).can
          hX₂ hU₂ hX₁ hU₁ n z := rfl

/-- The pair of an open subscheme. -/
abbrev openPair {X : Scheme} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    (U : X.Opens) : Pair K :=
  ⟨X, U.toScheme, sX, U.ι ≫ sX, U.ι, rfl⟩

/-- The pair of a smaller open inside an open subscheme. -/
abbrev nestedPair {X : Scheme} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    {W V : X.Opens} (h : W ≤ V) : Pair K :=
  ⟨V.toScheme, W.toScheme, V.ι ≫ sX, W.ι ≫ sX, X.homOfLE h,
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ sX) (Scheme.homOfLE_ι X h))⟩

/-- Restriction of an open pair to a second open. -/
def excisionHom {X : Scheme} [X.IsSeparated] (sX : X ⟶ Spec (CommRingCat.of K))
    (U V : X.Opens) :
    (openPair sX U).Hom (nestedPair sX (inf_le_right : U ⊓ V ≤ V)) where
  g := V.ι
  gV := X.homOfLE inf_le_left
  hg := rfl
  hgV := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ sX) (Scheme.homOfLE_ι X _))
  sq := (Scheme.homOfLE_ι X (inf_le_right : U ⊓ V ≤ V)).trans
    (Scheme.homOfLE_ι X (inf_le_left : U ⊓ V ≤ U)).symm

private theorem excision_trans_eq_can
    {p q : Pair K} {P : Pres p} {Q : Pres q} {a : p.Hom q} (m : P.Mor Q a)
    (hY : Nonempty (FinAffineCover p.Y)) (hV : Nonempty (FinAffineCover p.V))
    (hY' : Nonempty (FinAffineCover q.Y)) (hV' : Nonempty (FinAffineCover q.V)) (n : ℤ)
    {C₁ C₂ : KComplex K} (hC₁ : C₁ = P.complex) (hC₂ : C₂ = Q.complex)
    (f : KChainMap C₁ C₂) (hf : f.IsQuasiIso) (hmap : HEq f m.map)
    (E₁ : C₁.H n ≃ₗ[K] H_dR_support p.hj hY hV n)
    (E₂ : C₂.H n ≃ₗ[K] H_dR_support q.hj hY' hV' n)
    (hE₁ : HEq E₁ (P.equiv hY hV n)) (hE₂ : HEq E₂ (Q.equiv hY' hV' n))
    (z : H_dR_support p.hj hY hV n) :
    (E₁.symm.trans ((hf.equiv n).trans E₂)) z = m.can hY hV hY' hV' n z := by
  subst hC₁; subst hC₂; cases hmap; cases hE₁; cases hE₂; rfl

/-- Library excision is the canonical restriction to the second open. -/
theorem excision_eq_can {X : Scheme} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U.toScheme))
    (hV : Nonempty (FinAffineCover V.toScheme))
    (hUVcov : Nonempty (FinAffineCover (U ⊓ V).toScheme)) (n : ℤ)
    (z : H_dR_support (j := U.ι) (sX := sX) rfl hX hU n) :
    ∃ (P : Pres (openPair sX U)) (Q : Pres (nestedPair sX (inf_le_right : U ⊓ V ≤ V)))
      (m : P.Mor Q (excisionHom sX U V)),
        H_dR_support_excision sX hUV hX hU hV hUVcov n z = m.can hX hU hV hUVcov n z := by
  let Q := ExcisionCoverQuad.ofCovers hUV (Classical.choice hU) (Classical.choice hV)
  refine ⟨⟨Q.CovX, Q.CovU, Q.ρX, Q.hρX⟩, ⟨Q.CovV, Q.CovUV, Q.ρV, Q.hρV⟩,
    ⟨Q.πV, Q.πUV, Q.hπV, Q.hπUV, Q.hidx.symm⟩, ?_⟩
  unfold H_dR_support_excision
  exact excision_trans_eq_can
    (⟨Q.πV, Q.πUV, Q.hπV, Q.hπUV, Q.hidx.symm⟩ :
      (⟨Q.CovX, Q.CovU, Q.ρX, Q.hρX⟩ : Pres (openPair sX U)).Mor
        (⟨Q.CovV, Q.CovUV, Q.ρV, Q.hρV⟩ : Pres (nestedPair sX (inf_le_right : U ⊓ V ≤ V)))
        (excisionHom sX U V))
    hX hU hV hUVcov n rfl rfl
    (Q.map sX) (ExcisionCoverQuad.isQuasiIso_of_sup_eq_top sX hUV Q) HEq.rfl
    (H_dR_support_equiv (j := U.ι) (sX := sX) rfl hX hU Q.CovX Q.CovU Q.ρX Q.hρX n)
    (H_dR_support_equiv (j := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sX := V.ι ≫ sX)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) hV hUVcov Q.CovV Q.CovUV Q.ρV Q.hρV n)
    (pres_equiv_unbundled_heq rfl Q.CovX Q.CovU Q.ρX Q.hρX hX hU rfl rfl hX hU HEq.rfl)
    (pres_equiv_unbundled_heq (by rw [← Category.assoc, Scheme.homOfLE_ι])
      Q.CovV Q.CovUV Q.ρV Q.hρV hV hUVcov rfl rfl hV hUVcov HEq.rfl)
    z

end LibraryMaps

section OpenCongr

variable {K : Type} [CommRing K]

/-- Transport of supported cohomology along an equality of the smaller open. -/
def openCongr {X : Scheme} [X.IsSeparated]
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

/-- The equality transport is the canonical map of any presentation over the identity. -/
theorem openCongr_eq_can {X : Scheme} [X.IsSeparated]
    (s : X ⟶ Spec (CommRingCat.of K)) (V W W' : X.Opens) (hh : W = W')
    (hWV : W ≤ V) (hW'V : W' ≤ V) (hV : Nonempty (FinAffineCover V.toScheme))
    (hW : Nonempty (FinAffineCover W.toScheme)) (hW' : Nonempty (FinAffineCover W'.toScheme))
    (n : ℤ) (z : H_dR_support (nestedPair s hWV).hj hV hW n)
    {P : Pres (nestedPair s hWV)} {Q : Pres (nestedPair s hW'V)}
    {a : (nestedPair s hWV).Hom (nestedPair s hW'V)} (m : P.Mor Q a)
    (hg : a.g = 𝟙 _) (hgV : a.gV ≫ W.ι = W'.ι) :
    openCongr s V W W' hh hWV hW'V hV hW hW' n z = m.can hV hW hV hW' n z := by
  subst W'
  have hgV' : a.gV = 𝟙 _ := by
    apply (cancel_mono W.ι).mp
    rw [hgV, Category.id_comp]
  exact ((m.can_eq_of_eq (Pres.Mor.id P) hg hgV' hV hW hV hW n z).trans
    ((Pres.Mor.id P).refinement_can hV hW n z)).symm

end OpenCongr

section CoreBridge

open QcrGysinBTDivisorRoofClose (Core.Model Core.Hom)

variable {K : Type} [Field K] [CharZero K] {D E : Core.Model K}

/-- The divisor pair of a restriction of models. -/
abbrev pairZ (F : Core.Hom D E) : Pair K := ⟨D.Z, E.Z, D.sZ, E.sZ, F.fZ, F.hfZ⟩

/-- The ambient pair of a restriction of models. -/
abbrev pairM (F : Core.Hom D E) : Pair K := ⟨D.M, E.M, D.sM, E.sM, F.fM, F.hfM⟩

/-- The divisor covers of a restriction of models. -/
abbrev presZ (F : Core.Hom D E) : Pres (pairZ F) :=
  ⟨D.data.covZ, E.data.covZ, F.hom.ρ, F.hom.hρZ⟩

/-- The ambient covers of a restriction of models. -/
abbrev presM (F : Core.Hom D E) : Pres (pairM F) :=
  ⟨D.data.covM, E.data.covM, F.hom.ρ, F.hom.hρM⟩

end CoreBridge

section Unseal

open QcrGysinBTDivisorRoof

attribute [local semireducible] QcrGysinBTDivisorRoofClose.curveSupportExcision
attribute [local implicit_reducible] model complementModel

theorem sub_eq {α : Type} {a : α} (s : {x : α // x = a}) : s.val = a := s.property

theorem hcov0 : projectiveCurveComplement ⊔ divisorMVOpen 0 = ⊤ := by
  have h : divisorMVOpen 0 = projectiveProjectionNeighbourhood := by
    change projectionAmbientOpen 0 ⊔ projectionAmbientOpen 1 = _
    apply le_antisymm
    · exact sup_le (le_iSup _ 0) (le_iSup _ 1)
    · apply iSup_le
      intro a
      fin_cases a
      · exact le_sup_left
      · exact le_sup_right
  rw [h]
  exact projectiveCurveComplement_sup_projectionNeighbourhood

/-- The sealed excision equivalence, with its construction restored. -/
theorem curveSupportExcision_eq (n : ℤ) :
    curveSupportExcision n =
      ((H_dR_support_excision sAmbientP5L hcov0 hAmbientP5L
        (hProjectiveOpen projectiveCurveComplement) ⟨(model 0).data.covM⟩
        (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0)) n).toEquiv.trans
        (openCongr sAmbientP5L (divisorMVOpen 0)
          (projectiveCurveComplement ⊓ divisorMVOpen 0)
          (divisorMVOpen 0 ⊓ projectiveCurveComplement)
          (inf_comm _ _) inf_le_right inf_le_left ⟨(model 0).data.covM⟩
          (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0))
          ⟨(complementModel 0).data.covM⟩ n)) :=
  sub_eq _

/-- The curve-support excision is the canonical restriction to the union vertex. -/
theorem curveSupportExcision_can (n : ℤ)
    (z : H_dR_support (openPair sAmbientP5L projectiveCurveComplement).hj
      hAmbientP5L (hProjectiveOpen projectiveCurveComplement) n)
    {P : Pres (openPair sAmbientP5L projectiveCurveComplement)}
    {Q : Pres (nestedPair sAmbientP5L
      (inf_le_left : divisorMVOpen 0 ⊓ projectiveCurveComplement ≤ divisorMVOpen 0))}
    {a : (openPair sAmbientP5L projectiveCurveComplement).Hom (nestedPair sAmbientP5L
      (inf_le_left : divisorMVOpen 0 ⊓ projectiveCurveComplement ≤ divisorMVOpen 0))}
    (m : P.Mor Q a) (hg : a.g = (divisorMVOpen 0).ι)
    (hgV : a.gV ≫ projectiveCurveComplement.ι =
      (divisorMVOpen 0 ⊓ projectiveCurveComplement).ι) :
    curveSupportExcision n z =
      m.can hAmbientP5L (hProjectiveOpen projectiveCurveComplement)
        ⟨(model 0).data.covM⟩ ⟨(complementModel 0).data.covM⟩ n z := by
  obtain ⟨P₁, Q₁, m₁, h₁⟩ := excision_eq_can sAmbientP5L hcov0 hAmbientP5L
    (hProjectiveOpen projectiveCurveComplement) ⟨(model 0).data.covM⟩
    (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0)) n z
  let e : (nestedPair sAmbientP5L
      (inf_le_right : projectiveCurveComplement ⊓ divisorMVOpen 0 ≤ divisorMVOpen 0)).Iso
      (nestedPair sAmbientP5L
        (inf_le_left : divisorMVOpen 0 ⊓ projectiveCurveComplement ≤ divisorMVOpen 0)) :=
    { eY := Iso.refl _
      eV := ambientP5L.isoOfEq
        (inf_comm _ _ : divisorMVOpen 0 ⊓ projectiveCurveComplement =
          projectiveCurveComplement ⊓ divisorMVOpen 0)
      hY := Category.id_comp _
      hV := (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ sAmbientP5L) (Scheme.isoOfEq_hom_ι _ _))
      sq := by
        apply (cancel_mono (divisorMVOpen 0).ι).mp
        simp only [Category.assoc, Iso.refl_hom, Category.id_comp, Scheme.homOfLE_ι,
          Scheme.isoOfEq_hom_ι] }
  have h₂ := openCongr_eq_can sAmbientP5L (divisorMVOpen 0)
    (projectiveCurveComplement ⊓ divisorMVOpen 0)
    (divisorMVOpen 0 ⊓ projectiveCurveComplement)
    (inf_comm _ _) inf_le_right inf_le_left ⟨(model 0).data.covM⟩
    (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0))
    ⟨(complementModel 0).data.covM⟩ n
    (m₁.can hAmbientP5L (hProjectiveOpen projectiveCurveComplement) ⟨(model 0).data.covM⟩
      (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0)) n z)
    (Q₁.pullMor e) rfl (Scheme.isoOfEq_hom_ι ambientP5L
      (inf_comm _ _ : divisorMVOpen 0 ⊓ projectiveCurveComplement =
        projectiveCurveComplement ⊓ divisorMVOpen 0))
  have h₃ : H_dR_support_excision sAmbientP5L hcov0 hAmbientP5L
      (hProjectiveOpen projectiveCurveComplement) ⟨(model 0).data.covM⟩
      (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0)) n z =
      m₁.can hAmbientP5L (hProjectiveOpen projectiveCurveComplement) ⟨(model 0).data.covM⟩
      (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0)) n z := h₁
  have h₀ : curveSupportExcision n z =
      openCongr sAmbientP5L (divisorMVOpen 0)
        (projectiveCurveComplement ⊓ divisorMVOpen 0)
        (divisorMVOpen 0 ⊓ projectiveCurveComplement)
        (inf_comm _ _) inf_le_right inf_le_left ⟨(model 0).data.covM⟩
        (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0))
        ⟨(complementModel 0).data.covM⟩ n
        (H_dR_support_excision sAmbientP5L hcov0 hAmbientP5L
          (hProjectiveOpen projectiveCurveComplement) ⟨(model 0).data.covM⟩
          (hProjectiveOpen (projectiveCurveComplement ⊓ divisorMVOpen 0)) n z) :=
    congrArg (fun e : _ ≃ AmbientClass 0 n => e z) (curveSupportExcision_eq n)
  refine h₀.trans ?_
  rw [h₃, h₂, ← Pres.Mor.can_comp]
  apply Pres.Mor.can_eq_of_eq
  · change 𝟙 _ ≫ (divisorMVOpen 0).ι = a.g
    rw [Category.id_comp, hg]
  · apply (cancel_mono projectiveCurveComplement.ι).mp
    refine Eq.trans ?_ hgV.symm
    exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Scheme.homOfLE_ι ambientP5L
        (inf_le_left : projectiveCurveComplement ⊓ divisorMVOpen 0 ≤
          projectiveCurveComplement))).trans
        (Scheme.isoOfEq_hom_ι ambientP5L
          (inf_comm _ _ : divisorMVOpen 0 ⊓ projectiveCurveComplement =
            projectiveCurveComplement ⊓ divisorMVOpen 0)))

end Unseal

namespace MVB

section Boundary

variable {K : Type} [CommRing K] {G G' : GSq K}

/-- The Mayer--Vietoris boundary of a covered square, on canonical supported classes. -/
def covBoundary (S : G.Cov) (hS : S.chain.comparison.IsQuasiIso)
    (hAY : Nonempty (FinAffineCover G.pA.Y)) (hAV : Nonempty (FinAffineCover G.pA.V))
    (hDY : Nonempty (FinAffineCover G.pD.Y)) (hDV : Nonempty (FinAffineCover G.pD.V))
    (n : ℤ) (x : H_dR_support G.pD.hj hDY hDV n) : H_dR_support G.pA.hj hAY hAV (n + 1) :=
  S.A.equiv hAY hAV (n + 1)
    (mayerVietorisConnecting S.chain hS n ((S.D.equiv hDY hDV n).symm x))

/-- The boundary is natural for isomorphisms of covered squares. -/
theorem covBoundary_pull (S : G.Cov) (T : G'.Cov) (e : G.Iso G')
    (hS : S.chain.comparison.IsQuasiIso) (hT : T.chain.comparison.IsQuasiIso)
    (hAY : Nonempty (FinAffineCover G.pA.Y)) (hAV : Nonempty (FinAffineCover G.pA.V))
    (hDY : Nonempty (FinAffineCover G.pD.Y)) (hDV : Nonempty (FinAffineCover G.pD.V))
    (hAY' : Nonempty (FinAffineCover G'.pA.Y)) (hAV' : Nonempty (FinAffineCover G'.pA.V))
    (hDY' : Nonempty (FinAffineCover G'.pD.Y)) (hDV' : Nonempty (FinAffineCover G'.pD.V))
    (n : ℤ) (x : H_dR_support G.pD.hj hDY hDV n) :
    covBoundary T hT hAY' hAV' hDY' hDV' n ((S.D.pullMor e.D).can hDY hDV hDY' hDV' n x) =
      (S.A.pullMor e.A).can hAY hAV hAY' hAV' (n + 1)
        (covBoundary S hS hAY hAV hDY hDV n x) :=
  S.mv_pull T e hS hT hAY hAV hDY hDV hAY' hAV' hDY' hDV' n x

end Boundary

section Embedded

variable {K : Type} [CommRing K]

/-- Canonical maps agree when their morphisms agree after a monomorphism. -/
theorem can_eq_of_mono {p q : Pair K} {P₁ P₂ : Pres p} {Q₁ Q₂ : Pres q} {a b : p.Hom q}
    (m₁ : P₁.Mor Q₁ a) (m₂ : P₂.Mor Q₂ b) {T T' : Scheme}
    (ιY : p.Y ⟶ T) [Mono ιY] (ιV : p.V ⟶ T') [Mono ιV]
    (hg : a.g ≫ ιY = b.g ≫ ιY) (hgV : a.gV ≫ ιV = b.gV ≫ ιV)
    (hY : Nonempty (FinAffineCover p.Y)) (hV : Nonempty (FinAffineCover p.V))
    (hY' : Nonempty (FinAffineCover q.Y)) (hV' : Nonempty (FinAffineCover q.V))
    (n : ℤ) (z : H_dR_support p.hj hY hV n) :
    m₁.can hY hV hY' hV' n z = m₂.can hY hV hY' hV' n z :=
  m₁.can_eq_of_eq m₂ ((cancel_mono ιY).mp hg) ((cancel_mono ιV).mp hgV) hY hV hY' hV' n z

variable {T : Scheme} (sT : T ⟶ Spec (CommRingCat.of K))

theorem range_of_opensRange {A B : Scheme} (f : A ⟶ T) (g : B ⟶ T)
    [IsOpenImmersion f] [IsOpenImmersion g] (h : f.opensRange = g.opensRange) :
    Set.range f = Set.range g :=
  (Scheme.Hom.coe_opensRange f).symm.trans
    ((congrArg (fun O : T.Opens ↦ (O : Set T)) h).trans (Scheme.Hom.coe_opensRange g))

/-- Two pairs with the same images in a common scheme are isomorphic. -/
def pairIsoOfEmb {p q : Pair K} (pY : p.Y ⟶ T) (pV : p.V ⟶ T) (qY : q.Y ⟶ T) (qV : q.V ⟶ T)
    [IsOpenImmersion pY] [IsOpenImmersion pV] [IsOpenImmersion qY] [IsOpenImmersion qV]
    (hpY : pY ≫ sT = p.sY) (hpV : pV ≫ sT = p.sV)
    (hqY : qY ≫ sT = q.sY) (hqV : qV ≫ sT = q.sV)
    (hpj : p.j ≫ pY = pV) (hqj : q.j ≫ qY = qV)
    (rY : qY.opensRange = pY.opensRange) (rV : qV.opensRange = pV.opensRange) : p.Iso q where
  eY := IsOpenImmersion.isoOfRangeEq qY pY (range_of_opensRange qY pY rY)
  eV := IsOpenImmersion.isoOfRangeEq qV pV (range_of_opensRange qV pV rV)
  hY := by
    rw [← hpY, ← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, hqY]
  hV := by
    rw [← hpV, ← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, hqV]
  sq := by
    apply (cancel_mono pY).mp
    rw [Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, hqj, Category.assoc, hpj,
      IsOpenImmersion.isoOfRangeEq_hom_fac]

theorem pairIsoOfEmb_facY {p q : Pair K} (pY : p.Y ⟶ T) (pV : p.V ⟶ T)
    (qY : q.Y ⟶ T) (qV : q.V ⟶ T)
    [IsOpenImmersion pY] [IsOpenImmersion pV] [IsOpenImmersion qY] [IsOpenImmersion qV]
    (hpY : pY ≫ sT = p.sY) (hpV : pV ≫ sT = p.sV)
    (hqY : qY ≫ sT = q.sY) (hqV : qV ≫ sT = q.sV)
    (hpj : p.j ≫ pY = pV) (hqj : q.j ≫ qY = qV)
    (rY : qY.opensRange = pY.opensRange) (rV : qV.opensRange = pV.opensRange) :
    (pairIsoOfEmb sT pY pV qY qV hpY hpV hqY hqV hpj hqj rY rV).eY.hom ≫ pY = qY :=
  IsOpenImmersion.isoOfRangeEq_hom_fac qY pY (range_of_opensRange qY pY rY)

theorem pairIsoOfEmb_facV {p q : Pair K} (pY : p.Y ⟶ T) (pV : p.V ⟶ T)
    (qY : q.Y ⟶ T) (qV : q.V ⟶ T)
    [IsOpenImmersion pY] [IsOpenImmersion pV] [IsOpenImmersion qY] [IsOpenImmersion qV]
    (hpY : pY ≫ sT = p.sY) (hpV : pV ≫ sT = p.sV)
    (hqY : qY ≫ sT = q.sY) (hqV : qV ≫ sT = q.sV)
    (hpj : p.j ≫ pY = pV) (hqj : q.j ≫ qY = qV)
    (rY : qY.opensRange = pY.opensRange) (rV : qV.opensRange = pV.opensRange) :
    (pairIsoOfEmb sT pY pV qY qV hpY hpV hqY hqV hpj hqj rY rV).eV.hom ≫ pV = qV :=
  IsOpenImmersion.isoOfRangeEq_hom_fac qV pV (range_of_opensRange qV pV rV)

/-- Open embeddings of the eight schemes of a square of pairs into one scheme,
compatible with every morphism of the square. -/
structure Emb (G : GSq K) where
  aY : G.pA.Y ⟶ T
  aV : G.pA.V ⟶ T
  bY : G.pB.Y ⟶ T
  bV : G.pB.V ⟶ T
  cY : G.pC.Y ⟶ T
  cV : G.pC.V ⟶ T
  dY : G.pD.Y ⟶ T
  dV : G.pD.V ⟶ T
  [oaY : IsOpenImmersion aY]
  [oaV : IsOpenImmersion aV]
  [obY : IsOpenImmersion bY]
  [obV : IsOpenImmersion bV]
  [ocY : IsOpenImmersion cY]
  [ocV : IsOpenImmersion cV]
  [odY : IsOpenImmersion dY]
  [odV : IsOpenImmersion dV]
  saY : aY ≫ sT = G.pA.sY
  saV : aV ≫ sT = G.pA.sV
  sbY : bY ≫ sT = G.pB.sY
  sbV : bV ≫ sT = G.pB.sV
  scY : cY ≫ sT = G.pC.sY
  scV : cV ≫ sT = G.pC.sV
  sdY : dY ≫ sT = G.pD.sY
  sdV : dV ≫ sT = G.pD.sV
  jA : G.pA.j ≫ aY = aV
  jB : G.pB.j ≫ bY = bV
  jC : G.pC.j ≫ cY = cV
  jD : G.pD.j ≫ dY = dV
  fY : G.f.g ≫ aY = bY
  fV : G.f.gV ≫ aV = bV
  gY : G.g.g ≫ aY = cY
  gV : G.g.gV ≫ aV = cV
  hY : G.h.g ≫ bY = dY
  hV : G.h.gV ≫ bV = dV
  kY : G.k.g ≫ cY = dY
  kV : G.k.gV ≫ cV = dV

attribute [instance] Emb.oaY Emb.oaV Emb.obY Emb.obV Emb.ocY Emb.ocV Emb.odY Emb.odV

variable {sT} {G G' : GSq K}

/-- Squares of pairs with the same images in a common scheme are isomorphic. -/
def isoOfEmb (E : Emb sT G) (E' : Emb sT G')
    (rAY : E'.aY.opensRange = E.aY.opensRange) (rAV : E'.aV.opensRange = E.aV.opensRange)
    (rBY : E'.bY.opensRange = E.bY.opensRange) (rBV : E'.bV.opensRange = E.bV.opensRange)
    (rCY : E'.cY.opensRange = E.cY.opensRange) (rCV : E'.cV.opensRange = E.cV.opensRange)
    (rDY : E'.dY.opensRange = E.dY.opensRange) (rDV : E'.dV.opensRange = E.dV.opensRange) :
    G.Iso G' where
  A := pairIsoOfEmb sT E.aY E.aV E'.aY E'.aV E.saY E.saV E'.saY E'.saV E.jA E'.jA rAY rAV
  B := pairIsoOfEmb sT E.bY E.bV E'.bY E'.bV E.sbY E.sbV E'.sbY E'.sbV E.jB E'.jB rBY rBV
  C := pairIsoOfEmb sT E.cY E.cV E'.cY E'.cV E.scY E.scV E'.scY E'.scV E.jC E'.jC rCY rCV
  D := pairIsoOfEmb sT E.dY E.dV E'.dY E'.dV E.sdY E.sdV E'.sdY E'.sdV E.jD E'.jD rDY rDV
  hf := by
    apply (cancel_mono E.aY).mp
    rw [Category.assoc, pairIsoOfEmb_facY, E'.fY, Category.assoc, E.fY, pairIsoOfEmb_facY]
  hfV := by
    apply (cancel_mono E.aV).mp
    rw [Category.assoc, pairIsoOfEmb_facV, E'.fV, Category.assoc, E.fV, pairIsoOfEmb_facV]
  hg := by
    apply (cancel_mono E.aY).mp
    rw [Category.assoc, pairIsoOfEmb_facY, E'.gY, Category.assoc, E.gY, pairIsoOfEmb_facY]
  hgV := by
    apply (cancel_mono E.aV).mp
    rw [Category.assoc, pairIsoOfEmb_facV, E'.gV, Category.assoc, E.gV, pairIsoOfEmb_facV]
  hh := by
    apply (cancel_mono E.bY).mp
    rw [Category.assoc, pairIsoOfEmb_facY, E'.hY, Category.assoc, E.hY, pairIsoOfEmb_facY]
  hhV := by
    apply (cancel_mono E.bV).mp
    rw [Category.assoc, pairIsoOfEmb_facV, E'.hV, Category.assoc, E.hV, pairIsoOfEmb_facV]
  hk := by
    apply (cancel_mono E.cY).mp
    rw [Category.assoc, pairIsoOfEmb_facY, E'.kY, Category.assoc, E.kY, pairIsoOfEmb_facY]
  hkV := by
    apply (cancel_mono E.cV).mp
    rw [Category.assoc, pairIsoOfEmb_facV, E'.kV, Category.assoc, E.kV, pairIsoOfEmb_facV]

theorem isoOfEmb_A_facY (E : Emb sT G) (E' : Emb sT G')
    (rAY : E'.aY.opensRange = E.aY.opensRange) (rAV : E'.aV.opensRange = E.aV.opensRange)
    (rBY : E'.bY.opensRange = E.bY.opensRange) (rBV : E'.bV.opensRange = E.bV.opensRange)
    (rCY : E'.cY.opensRange = E.cY.opensRange) (rCV : E'.cV.opensRange = E.cV.opensRange)
    (rDY : E'.dY.opensRange = E.dY.opensRange) (rDV : E'.dV.opensRange = E.dV.opensRange) :
    (isoOfEmb E E' rAY rAV rBY rBV rCY rCV rDY rDV).A.eY.hom ≫ E.aY = E'.aY :=
  pairIsoOfEmb_facY sT E.aY E.aV E'.aY E'.aV E.saY E.saV E'.saY E'.saV
    E.jA E'.jA rAY rAV

theorem isoOfEmb_A_facV (E : Emb sT G) (E' : Emb sT G')
    (rAY : E'.aY.opensRange = E.aY.opensRange) (rAV : E'.aV.opensRange = E.aV.opensRange)
    (rBY : E'.bY.opensRange = E.bY.opensRange) (rBV : E'.bV.opensRange = E.bV.opensRange)
    (rCY : E'.cY.opensRange = E.cY.opensRange) (rCV : E'.cV.opensRange = E.cV.opensRange)
    (rDY : E'.dY.opensRange = E.dY.opensRange) (rDV : E'.dV.opensRange = E.dV.opensRange) :
    (isoOfEmb E E' rAY rAV rBY rBV rCY rCV rDY rDV).A.eV.hom ≫ E.aV = E'.aV :=
  pairIsoOfEmb_facV sT E.aY E.aV E'.aY E'.aV E.saY E.saV E'.saY E'.saV
    E.jA E'.jA rAY rAV

theorem isoOfEmb_D_facY (E : Emb sT G) (E' : Emb sT G')
    (rAY : E'.aY.opensRange = E.aY.opensRange) (rAV : E'.aV.opensRange = E.aV.opensRange)
    (rBY : E'.bY.opensRange = E.bY.opensRange) (rBV : E'.bV.opensRange = E.bV.opensRange)
    (rCY : E'.cY.opensRange = E.cY.opensRange) (rCV : E'.cV.opensRange = E.cV.opensRange)
    (rDY : E'.dY.opensRange = E.dY.opensRange) (rDV : E'.dV.opensRange = E.dV.opensRange) :
    (isoOfEmb E E' rAY rAV rBY rBV rCY rCV rDY rDV).D.eY.hom ≫ E.dY = E'.dY :=
  pairIsoOfEmb_facY sT E.dY E.dV E'.dY E'.dV E.sdY E.sdV E'.sdY E'.sdV
    E.jD E'.jD rDY rDV

theorem isoOfEmb_D_facV (E : Emb sT G) (E' : Emb sT G')
    (rAY : E'.aY.opensRange = E.aY.opensRange) (rAV : E'.aV.opensRange = E.aV.opensRange)
    (rBY : E'.bY.opensRange = E.bY.opensRange) (rBV : E'.bV.opensRange = E.bV.opensRange)
    (rCY : E'.cY.opensRange = E.cY.opensRange) (rCV : E'.cV.opensRange = E.cV.opensRange)
    (rDY : E'.dY.opensRange = E.dY.opensRange) (rDV : E'.dV.opensRange = E.dV.opensRange) :
    (isoOfEmb E E' rAY rAV rBY rBV rCY rCV rDY rDV).D.eV.hom ≫ E.dV = E'.dV :=
  pairIsoOfEmb_facV sT E.dY E.dV E'.dY E'.dV E.sdY E.sdV E'.sdY E'.sdV
    E.jD E'.jD rDY rDV

end Embedded

section ExcisionMapSquare

attribute [local irreducible] pullbackChainMap

variable {K : Type} [CommRing K]
variable {X Y : Scheme} [X.IsSeparated] [Y.IsSeparated]
variable {sX : X ⟶ Spec (CommRingCat.of K)} {sY : Y ⟶ Spec (CommRingCat.of K)}
variable {U V : X.Opens} {U' V' : Y.Opens}
variable {QX : ExcisionCoverQuad U V} {QY : ExcisionCoverQuad U' V'}

/-- The square of pairs underlying a supported excision cover map. -/
abbrev semGSq (E : SupportExcisionCoverMap sX sY QX QY) : GSq K where
  pA := Pair.mk' E.overX
  pB := Pair.mk' E.overU
  pC := Pair.mk' E.overV
  pD := Pair.mk' E.overUV
  f := ⟨U.ι, U'.ι, rfl, rfl, E.squareU⟩
  g := ⟨V.ι, V'.ι, rfl, rfl, E.squareV⟩
  h := ⟨X.homOfLE inf_le_left, Y.homOfLE inf_le_left,
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ sX) (Scheme.homOfLE_ι X _)),
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ sY) (Scheme.homOfLE_ι Y _)),
    E.squareLeft⟩
  k := ⟨X.homOfLE inf_le_right, Y.homOfLE inf_le_right,
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ sX) (Scheme.homOfLE_ι X _)),
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ sY) (Scheme.homOfLE_ι Y _)),
    E.squareRight⟩
  comm_g := (Scheme.homOfLE_ι X (inf_le_left : U ⊓ V ≤ U)).trans
    (Scheme.homOfLE_ι X (inf_le_right : U ⊓ V ≤ V)).symm
  comm_gV := (Scheme.homOfLE_ι Y (inf_le_left : U' ⊓ V' ≤ U')).trans
    (Scheme.homOfLE_ι Y (inf_le_right : U' ⊓ V' ≤ V')).symm

/-- The covers of a supported excision cover map. -/
abbrev semCov (E : SupportExcisionCoverMap sX sY QX QY) : (semGSq E).Cov where
  A := ⟨QX.CovX, QY.CovX, E.rX, E.hrX⟩
  B := ⟨QX.CovU, QY.CovU, E.rU, E.hrU⟩
  C := ⟨QX.CovV, QY.CovV, E.rV, E.hrV⟩
  D := ⟨QX.CovUV, QY.CovUV, E.rUV, E.hrUV⟩
  f := ⟨QX.ρX, QY.ρX, QX.hρX, QY.hρX, E.indicesU.symm⟩
  g := ⟨QX.πV, QY.πV, QX.hπV, QY.hπV, E.indicesV.symm⟩
  h := ⟨QX.πUV, QY.πUV, QX.hπUV, QY.hπUV, E.indicesLeft.symm⟩
  k := ⟨QX.ρV, QY.ρV, QX.hρV, QY.hρV, E.indicesRight.symm⟩
  idx_whole := QX.hidx.symm
  idx_off := QY.hidx.symm

theorem semCov_chain (E : SupportExcisionCoverMap sX sY QX QY) :
    (semCov E).chain = E.chainMap.fiber := rfl

private theorem sem_mv_core {G : GSq K} (S : G.Cov) (Sq : KChainSquare K)
    (hSq : S.chain = Sq)
    (hSq_qi : Sq.comparison.IsQuasiIso) (hS_qi : S.chain.comparison.IsQuasiIso)
    (hAY : Nonempty (FinAffineCover G.pA.Y)) (hAV : Nonempty (FinAffineCover G.pA.V))
    (hDY : Nonempty (FinAffineCover G.pD.Y)) (hDV : Nonempty (FinAffineCover G.pD.V)) (n : ℤ)
    (eA : Sq.A.H (n + 1) ≃ₗ[K] H_dR_support G.pA.hj hAY hAV (n + 1))
    (eD : Sq.D.H n ≃ₗ[K] H_dR_support G.pD.hj hDY hDV n)
    (heA : HEq eA (S.A.equiv hAY hAV (n + 1))) (heD : HEq eD (S.D.equiv hDY hDV n))
    (u : H_dR_support G.pD.hj hDY hDV n) :
    (eA.toLinearMap.comp ((mayerVietorisConnecting Sq hSq_qi n).comp eD.symm.toLinearMap)) u =
      covBoundary S hS_qi hAY hAV hDY hDV n u := by
  subst hSq; cases heA; cases heD; rfl

/-- The supported boundary in the presentation language. -/
theorem sem_mv (E : SupportExcisionCoverMap sX sY QX QY)
    (hX : U ⊔ V = ⊤) (hY : U' ⊔ V' = ⊤)
    (hS : (semCov E).chain.comparison.IsQuasiIso) (n : ℤ) (u : E.OverlapClass n) :
    supportedMayerVietorisConnecting E hX hY n u =
      covBoundary (semCov E) hS ⟨QX.CovX⟩ ⟨QY.CovX⟩ ⟨QX.CovUV⟩ ⟨QY.CovUV⟩ n u :=
  sem_mv_core (semCov E) E.chainMap.fiber (semCov_chain E)
    (E.chainMap.fiber_comparison_isQuasiIso
      (QX.comparison_isQuasiIso sX hX) (QY.comparison_isQuasiIso sY hY))
    hS ⟨QX.CovX⟩ ⟨QY.CovX⟩ ⟨QX.CovUV⟩ ⟨QY.CovUV⟩ n
    (E.globalEquiv (n + 1)) (E.overlapEquiv n)
    (pres_equiv_unbundled_heq E.overX QX.CovX QY.CovX E.rX E.hrX
      ⟨QX.CovX⟩ ⟨QY.CovX⟩ rfl (p := (semGSq E).pA) rfl ⟨QX.CovX⟩ ⟨QY.CovX⟩
      (P := (semCov E).A) HEq.rfl)
    (pres_equiv_unbundled_heq E.overUV QX.CovUV QY.CovUV E.rUV E.hrUV
      ⟨QX.CovUV⟩ ⟨QY.CovUV⟩ rfl (p := (semGSq E).pD) rfl ⟨QX.CovUV⟩ ⟨QY.CovUV⟩
      (P := (semCov E).D) HEq.rfl) u

theorem sem_comparison (E : SupportExcisionCoverMap sX sY QX QY)
    (hX : U ⊔ V = ⊤) (hY : U' ⊔ V' = ⊤) :
    (semCov E).chain.comparison.IsQuasiIso :=
  E.chainMap.fiber_comparison_isQuasiIso
    (QX.comparison_isQuasiIso sX hX) (QY.comparison_isQuasiIso sY hY)

variable {T : Scheme} {sT : T ⟶ Spec (CommRingCat.of K)}

/-- Embeddings of a supported excision cover map whose two schemes are open in `T`. -/
def semEmb (E : SupportExcisionCoverMap sX sY QX QY)
    (xT : X ⟶ T) (yT : Y ⟶ T) [IsOpenImmersion xT] [IsOpenImmersion yT]
    (hx : xT ≫ sT = sX) (hy : yT ≫ sT = sY) (hj : E.jX ≫ xT = yT) :
    Emb sT (semGSq E) where
  aY := xT
  aV := yT
  bY := U.ι ≫ xT
  bV := U'.ι ≫ yT
  cY := V.ι ≫ xT
  cV := V'.ι ≫ yT
  dY := (U ⊓ V).ι ≫ xT
  dV := (U' ⊓ V').ι ≫ yT
  saY := hx
  saV := hy
  sbY := by rw [Category.assoc, hx]
  sbV := by rw [Category.assoc, hy]
  scY := by rw [Category.assoc, hx]
  scV := by rw [Category.assoc, hy]
  sdY := by rw [Category.assoc, hx]
  sdV := by rw [Category.assoc, hy]
  jA := hj
  jB := by rw [← Category.assoc, E.squareU, Category.assoc, hj]
  jC := by rw [← Category.assoc, E.squareV, Category.assoc, hj]
  jD := by
    rw [← Scheme.homOfLE_ι X (inf_le_left : U ⊓ V ≤ U), Category.assoc,
      ← Category.assoc, ← Category.assoc, E.squareLeft, Category.assoc, Category.assoc,
      ← Category.assoc E.jU, E.squareU, Category.assoc, hj, ← Category.assoc,
      Scheme.homOfLE_ι]
  fY := rfl
  fV := rfl
  gY := rfl
  gV := rfl
  hY := by rw [← Category.assoc, Scheme.homOfLE_ι]
  hV := by rw [← Category.assoc, Scheme.homOfLE_ι]
  kY := by rw [← Category.assoc, Scheme.homOfLE_ι]
  kV := by rw [← Category.assoc, Scheme.homOfLE_ι]

end ExcisionMapSquare

section Opens

open QcrGysinBTDivisorRoof QcrGysinBTGlobalOuterMVConcrete QcrGysinBTCurveCoverMV

attribute [local implicit_reducible] concreteCoverSystem concreteComplementCoverSystem
attribute [local implicit_reducible] concreteSupportInclusion projectionOpenHom projectionVertex
attribute [local implicit_reducible] vertexOpen AffineOpenCoverSystem.complementSystem

theorem homOfLE_sq {X : Scheme} {A B C D : X.Opens} (h₁ : A ≤ B) (h₂ : B ≤ D)
    (h₃ : A ≤ C) (h₄ : C ≤ D) :
    X.homOfLE h₁ ≫ X.homOfLE h₂ = X.homOfLE h₃ ≫ X.homOfLE h₄ := by
  rw [Scheme.homOfLE_homOfLE, Scheme.homOfLE_homOfLE]

/-- The divisor vertex opens of the roof. -/
abbrev Wv (v : Fin 4) : ambientXL.Opens := ambientToProjective ⁻¹ᵁ divisorMVOpen v

/-- Their curve-complement opens. -/
abbrev Ov (v : Fin 4) : ambientXL.Opens :=
  ambientToProjective ⁻¹ᵁ (divisorMVOpen v ⊓ projectiveCurveComplement)

theorem Ov_le (v : Fin 4) : Ov v ≤ Wv v := ambientToProjective.preimage_mono inf_le_left

theorem W10 : Wv 1 ≤ Wv 0 :=
  ambientToProjective.preimage_mono (le_sup_left : divisorMVOpen 1 ≤ divisorMVOpen 0)
theorem W20 : Wv 2 ≤ Wv 0 :=
  ambientToProjective.preimage_mono (le_sup_right : divisorMVOpen 2 ≤ divisorMVOpen 0)
theorem W31 : Wv 3 ≤ Wv 1 :=
  ambientToProjective.preimage_mono (inf_le_left : divisorMVOpen 3 ≤ divisorMVOpen 1)
theorem W32 : Wv 3 ≤ Wv 2 :=
  ambientToProjective.preimage_mono (inf_le_right : divisorMVOpen 3 ≤ divisorMVOpen 2)
theorem O10 : Ov 1 ≤ Ov 0 :=
  ambientToProjective.preimage_mono
    (inf_le_inf_right _ (le_sup_left : divisorMVOpen 1 ≤ divisorMVOpen 0))
theorem O20 : Ov 2 ≤ Ov 0 :=
  ambientToProjective.preimage_mono
    (inf_le_inf_right _ (le_sup_right : divisorMVOpen 2 ≤ divisorMVOpen 0))
theorem O31 : Ov 3 ≤ Ov 1 :=
  ambientToProjective.preimage_mono
    (inf_le_inf_right _ (inf_le_left : divisorMVOpen 3 ≤ divisorMVOpen 1))
theorem O32 : Ov 3 ≤ Ov 2 :=
  ambientToProjective.preimage_mono
    (inf_le_inf_right _ (inf_le_right : divisorMVOpen 3 ≤ divisorMVOpen 2))

theorem Wv0 : Wv 0 = N_X := by
  change ambientToProjective ⁻¹ᵁ (projectionAmbientOpen 0 ⊔ projectionAmbientOpen 1) = X₀ ⊔ X₁
  rw [Scheme.Hom.preimage_sup, ← X_eq_preimage, ← X_eq_preimage]

theorem Wv1 : Wv 1 = X₀ := (X_eq_preimage 0).symm

theorem Wv2 : Wv 2 = X₁ := (X_eq_preimage 1).symm

theorem Wv3 : Wv 3 = X₀₁ := overlap_hypersurface

theorem Ov_eq (v : Fin 4) : Ov v = U_C ⊓ Wv v := by
  change ambientToProjective ⁻¹ᵁ (divisorMVOpen v ⊓ projectiveCurveComplement) = _
  rw [Scheme.Hom.preimage_inf, ambientToProjective_preimage_curveComplement, inf_comm]

theorem range_nested {S : Scheme} (N A : S.Opens) (h : A ≤ N) :
    ((N.ι ⁻¹ᵁ A).ι ≫ N.ι).opensRange = A := by
  rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
    inf_eq_right.mpr h]

theorem range_nested_inf {S : Scheme} (N A B : S.Opens) (h : A ≤ N) :
    ((N.ι ⁻¹ᵁ A ⊓ N.ι ⁻¹ᵁ B).ι ≫ N.ι).opensRange = A ⊓ B := by
  rw [← Scheme.Hom.preimage_inf]
  exact range_nested N (A ⊓ B) (inf_le_left.trans h)

/-- The concrete supported square is embedded in the hypersurface. -/
def concEmb : Emb sAmbientXL (semGSq concreteSupportExcisionMap) :=
  semEmb concreteSupportExcisionMap
    (systemUnion concreteCoverSystem (1, 0) (0, 1)).ι
    (systemUnion concreteComplementCoverSystem (1, 0) (0, 1)).ι rfl rfl
    (Scheme.homOfLE_ι ambientXL (concreteSupportInclusion.open_le ((1, 0) ⊔ (0, 1))))

theorem conc_rAY : concEmb.aY.opensRange = Wv 0 :=
  (Scheme.Opens.opensRange_ι _).trans Wv0.symm

theorem conc_rAV : concEmb.aV.opensRange = Ov 0 :=
  (Scheme.Opens.opensRange_ι _).trans ((Ov_eq 0).trans (congrArg (U_C ⊓ ·) Wv0)).symm

theorem conc_rBY : concEmb.bY.opensRange = Wv 1 :=
  (range_nested _ _ (OrderHomClass.mono concreteCoverSystem.open_ le_sup_left)).trans Wv1.symm

theorem conc_rBV : concEmb.bV.opensRange = Ov 1 :=
  (range_nested _ _ (OrderHomClass.mono concreteComplementCoverSystem.open_ le_sup_left)).trans
    ((Ov_eq 1).trans (congrArg (U_C ⊓ ·) Wv1)).symm

theorem conc_rCY : concEmb.cY.opensRange = Wv 2 :=
  (range_nested _ _ (OrderHomClass.mono concreteCoverSystem.open_ le_sup_right)).trans Wv2.symm

theorem conc_rCV : concEmb.cV.opensRange = Ov 2 :=
  (range_nested _ _ (OrderHomClass.mono concreteComplementCoverSystem.open_ le_sup_right)).trans
    ((Ov_eq 2).trans (congrArg (U_C ⊓ ·) Wv2)).symm

theorem conc_rDY : concEmb.dY.opensRange = Wv 3 :=
  (range_nested_inf _ _ _ (OrderHomClass.mono concreteCoverSystem.open_ le_sup_left)).trans
    Wv3.symm

theorem conc_rDV : concEmb.dV.opensRange = Ov 3 :=
  (range_nested_inf _ _ _
    (OrderHomClass.mono concreteComplementCoverSystem.open_ le_sup_left)).trans
    ((Ov_eq 3).trans ((congrArg (U_C ⊓ ·) Wv3).trans (inf_inf_distrib_left _ _ _))).symm

end Opens

section Transports

variable {K : Type} [CommRing K]

/-- A library transport isomorphism is canonical, with its images recorded. -/
theorem iso_can_exists {X₁ X₂ U₁ U₂ : Scheme}
    [X₁.IsSeparated] [X₂.IsSeparated] [U₁.IsSeparated] [U₂.IsSeparated]
    {sX₁ : X₁ ⟶ Spec (CommRingCat.of K)} {sX₂ : X₂ ⟶ Spec (CommRingCat.of K)}
    {sU₁ : U₁ ⟶ Spec (CommRingCat.of K)} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K)}
    {j₁ : U₁ ⟶ X₁} {j₂ : U₂ ⟶ X₂} (hj₁ : j₁ ≫ sX₁ = sU₁) (hj₂ : j₂ ≫ sX₂ = sU₂)
    (eX : X₁ ≅ X₂) (eU : U₁ ≅ U₂) (heX : eX.hom ≫ sX₂ = sX₁) (heU : eU.hom ≫ sU₂ = sU₁)
    (hsq : eU.hom ≫ j₂ = j₁ ≫ eX.hom)
    (hX₁ : Nonempty (FinAffineCover X₁)) (hX₂ : Nonempty (FinAffineCover X₂))
    (hU₁ : Nonempty (FinAffineCover U₁)) (hU₂ : Nonempty (FinAffineCover U₂)) (n : ℤ)
    {T : Scheme} (ιY : X₂ ⟶ T) (ιY' : X₁ ⟶ T) (hι : eX.hom ≫ ιY = ιY')
    (z : H_dR_support hj₂ hX₂ hU₂ n) :
    ∃ (P : Pres (Pair.mk' hj₂)) (Q : Pres (Pair.mk' hj₁))
      (a : (Pair.mk' hj₂).Hom (Pair.mk' hj₁)) (m : P.Mor Q a),
      (a.g ≫ ιY = ιY' ∧ a.gV ≫ (j₂ ≫ ιY) = j₁ ≫ ιY') ∧
      H_dR_support_iso hj₁ hj₂ eX eU heX heU hsq hX₁ hX₂ hU₁ hU₂ n z =
        m.can hX₂ hU₂ hX₁ hU₁ n z :=
  ⟨_, _, _, (Pres.canonical (Pair.mk' hj₂) hX₂ hU₂).pullMor
      (⟨eX, eU, heX, heU, hsq.symm⟩ : (Pair.mk' hj₂).Iso (Pair.mk' hj₁)),
    ⟨hι, (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ ιY) hsq).trans
      ((Category.assoc _ _ _).trans (congrArg (j₁ ≫ ·) hι)))⟩,
    iso_eq_can hj₁ hj₂ eX eU heX heU hsq hX₁ hX₂ hU₁ hU₂ n z⟩

private theorem iso_can_exists_of_eq {X₁ X₂ U₁ U₂ : Scheme}
    [X₁.IsSeparated] [X₂.IsSeparated] [U₁.IsSeparated] [U₂.IsSeparated]
    {sX₁ : X₁ ⟶ Spec (CommRingCat.of K)} {sX₂ : X₂ ⟶ Spec (CommRingCat.of K)}
    {sU₁ : U₁ ⟶ Spec (CommRingCat.of K)} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K)}
    {j₁ : U₁ ⟶ X₁} {j₂ : U₂ ⟶ X₂} (hj₁ : j₁ ≫ sX₁ = sU₁) (hj₂ : j₂ ≫ sX₂ = sU₂)
    (eX : X₁ ≅ X₂) (eU : U₁ ≅ U₂) (heX : eX.hom ≫ sX₂ = sX₁) (heU : eU.hom ≫ sU₂ = sU₁)
    (hsq : eU.hom ≫ j₂ = j₁ ≫ eX.hom)
    (hX₁ : Nonempty (FinAffineCover X₁)) (hX₂ : Nonempty (FinAffineCover X₂))
    (hU₁ : Nonempty (FinAffineCover U₁)) (hU₂ : Nonempty (FinAffineCover U₂)) (n : ℤ)
    {T : Scheme} (ιY : X₂ ⟶ T) (ιY' : X₁ ⟶ T) (hι : eX.hom ≫ ιY = ιY')
    (f : H_dR_support hj₂ hX₂ hU₂ n ≃ₗ[K] H_dR_support hj₁ hX₁ hU₁ n)
    (hf : f = H_dR_support_iso hj₁ hj₂ eX eU heX heU hsq hX₁ hX₂ hU₁ hU₂ n)
    (z : H_dR_support hj₂ hX₂ hU₂ n) :
    ∃ (P : Pres (Pair.mk' hj₂)) (Q : Pres (Pair.mk' hj₁))
      (a : (Pair.mk' hj₂).Hom (Pair.mk' hj₁)) (m : P.Mor Q a),
      (a.g ≫ ιY = ιY' ∧ a.gV ≫ (j₂ ≫ ιY) = j₁ ≫ ιY') ∧
      f z = m.can hX₂ hU₂ hX₁ hU₁ n z := by
  subst hf
  exact iso_can_exists hj₁ hj₂ eX eU heX heU hsq hX₁ hX₂ hU₁ hU₂ n ιY ιY' hι z

end Transports

section ConcreteTransports

open QcrGysinBTDivisorRoof QcrGysinBTGlobalOuterMVConcrete QcrGysinBTCurveCoverMV

attribute [local implicit_reducible] concreteCoverSystem concreteComplementCoverSystem
attribute [local implicit_reducible] concreteSupportInclusion projectionOpenHom projectionVertex
attribute [local implicit_reducible] vertexOpen AffineOpenCoverSystem.complementSystem

/-- The actual curve overlap pair. -/
abbrev overlapPair : Pair GenericField :=
  ⟨X₀₁.toScheme, curveOverlapOff.toScheme, X₀₁.ι ≫ sAmbientXL,
    curveOverlapOff.ι ≫ X₀₁.ι ≫ sAmbientXL, curveOverlapOff.ι, rfl⟩

/-- The transport of the curve overlap to the concrete square is canonical. -/
theorem overlapToConcrete_can (x : CurveOverlapSupport hOff) :
    ∃ (P : Pres overlapPair) (Q : Pres (semGSq concreteSupportExcisionMap).pD)
      (a : overlapPair.Hom (semGSq concreteSupportExcisionMap).pD) (m : P.Mor Q a),
      (a.g ≫ X₀₁.ι = concEmb.dY ∧
        a.gV ≫ (curveOverlapOff.ι ≫ X₀₁.ι) =
          concreteSupportExcisionMap.jUV ≫ concEmb.dY) ∧
      curveOverlapToConcrete x = m.can overlapAmbientCover hOff
        ⟨(systemExcisionQuad concreteCoverSystem (1, 0) (0, 1)).CovUV⟩
        ⟨(systemExcisionQuad concreteComplementCoverSystem (1, 0) (0, 1)).CovUV⟩ 9 x :=
  iso_can_exists_of_eq _ _ _ _ _ _ _ _ _ _ _ 9 X₀₁.ι concEmb.dY
    (systemOverlapIso_fac concreteCoverSystem (1, 0) (0, 1)) curveOverlapToConcrete rfl x

/-- Excision of the global curve support is canonical. -/
theorem globalToConcrete_can (z : CurveGlobalSupport) :
    ∃ (P : Pres (openPair sAmbientXL U_C))
      (Q : Pres (nestedPair sAmbientXL (inf_le_right : U_C ⊓ N_X ≤ N_X)))
      (m : P.Mor Q (excisionHom sAmbientXL U_C N_X)),
      curveGlobalToConcrete z = m.can hAmbient hUC
        ⟨(systemExcisionQuad concreteCoverSystem (1, 0) (0, 1)).CovX⟩
        ⟨(systemExcisionQuad concreteComplementCoverSystem (1, 0) (0, 1)).CovX⟩ 10 z := by
  unfold curveGlobalToConcrete
  exact excision_eq_can sAmbientXL _ hAmbient hUC _ _ 10 z

/-- The transport of the curve overlap to the roof is canonical. -/
theorem overlapToRoof_can (x : CurveOverlapSupport hOff) :
    ∃ (P : Pres overlapPair)
      (Q : Pres (Pair.mk' (openHypersurface_structure
        (inf_le_left : divisorMVOpen 3 ⊓ projectiveCurveComplement ≤ divisorMVOpen 3))))
      (a : overlapPair.Hom (Pair.mk' (openHypersurface_structure
        (inf_le_left : divisorMVOpen 3 ⊓ projectiveCurveComplement ≤ divisorMVOpen 3))))
      (m : P.Mor Q a),
      (a.g ≫ X₀₁.ι = (Wv 3).ι ∧
        a.gV ≫ (curveOverlapOff.ι ≫ X₀₁.ι) = ambientXL.homOfLE (Ov_le 3) ≫ (Wv 3).ι) ∧
      curveOverlapSupportEquiv x = m.can overlapAmbientCover hOff
        ⟨(divisorMVData 3).covZ⟩ ⟨(divisorMVComplementData 3).covZ⟩ 9 x :=
  iso_can_exists_of_eq _ _ _ _ _ _ _ _ _ _ _ 9 X₀₁.ι (Wv 3).ι
    (IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _) curveOverlapSupportEquiv rfl x

end ConcreteTransports

section GenericCube

open QcrGysinBTDivisorRoofClose (Core.Cube)

attribute [local irreducible] pullbackChainMap

variable {K : Type} [Field K] [CharZero K]

/-- The geometric and index commutations presenting a cube's divisor square. -/
structure CubeComm (Q : Core.Cube K) : Prop where
  sf : Q.b.fZ ≫ Q.whole.f.fZ = Q.off.f.fZ ≫ Q.a.fZ
  sg : Q.c.fZ ≫ Q.whole.g.fZ = Q.off.g.fZ ≫ Q.a.fZ
  sh : Q.d.fZ ≫ Q.whole.h.fZ = Q.off.h.fZ ≫ Q.b.fZ
  sk : Q.d.fZ ≫ Q.whole.k.fZ = Q.off.k.fZ ≫ Q.c.fZ
  cg : Q.whole.h.fZ ≫ Q.whole.f.fZ = Q.whole.k.fZ ≫ Q.whole.g.fZ
  cgV : Q.off.h.fZ ≫ Q.off.f.fZ = Q.off.k.fZ ≫ Q.off.g.fZ
  idxf : Q.a.hom.ρ ∘ Q.off.f.hom.ρ = Q.whole.f.hom.ρ ∘ Q.b.hom.ρ
  idxg : Q.a.hom.ρ ∘ Q.off.g.hom.ρ = Q.whole.g.hom.ρ ∘ Q.c.hom.ρ
  idxh : Q.b.hom.ρ ∘ Q.off.h.hom.ρ = Q.whole.h.hom.ρ ∘ Q.d.hom.ρ
  idxk : Q.c.hom.ρ ∘ Q.off.k.hom.ρ = Q.whole.k.hom.ρ ∘ Q.d.hom.ρ
  idxw : Q.whole.f.hom.ρ ∘ Q.whole.h.hom.ρ = Q.whole.g.hom.ρ ∘ Q.whole.k.hom.ρ
  idxo : Q.off.f.hom.ρ ∘ Q.off.h.hom.ρ = Q.off.g.hom.ρ ∘ Q.off.k.hom.ρ

variable (Q : Core.Cube K) (hQ : CubeComm Q)

/-- The square of divisor pairs of a cube. -/
def cubeGSqOf : GSq K where
  pA := pairZ Q.a
  pB := pairZ Q.b
  pC := pairZ Q.c
  pD := pairZ Q.d
  f := ⟨Q.whole.f.fZ, Q.off.f.fZ, Q.whole.f.hfZ, Q.off.f.hfZ, hQ.sf⟩
  g := ⟨Q.whole.g.fZ, Q.off.g.fZ, Q.whole.g.hfZ, Q.off.g.hfZ, hQ.sg⟩
  h := ⟨Q.whole.h.fZ, Q.off.h.fZ, Q.whole.h.hfZ, Q.off.h.hfZ, hQ.sh⟩
  k := ⟨Q.whole.k.fZ, Q.off.k.fZ, Q.whole.k.hfZ, Q.off.k.hfZ, hQ.sk⟩
  comm_g := hQ.cg
  comm_gV := hQ.cgV

/-- The divisor covers of a cube. -/
def cubeCovOf : (cubeGSqOf Q hQ).Cov where
  A := presZ Q.a
  B := presZ Q.b
  C := presZ Q.c
  D := presZ Q.d
  f := ⟨Q.whole.f.hom.ρ, Q.off.f.hom.ρ, Q.whole.f.hom.hρZ, Q.off.f.hom.hρZ, hQ.idxf⟩
  g := ⟨Q.whole.g.hom.ρ, Q.off.g.hom.ρ, Q.whole.g.hom.hρZ, Q.off.g.hom.hρZ, hQ.idxg⟩
  h := ⟨Q.whole.h.hom.ρ, Q.off.h.hom.ρ, Q.whole.h.hom.hρZ, Q.off.h.hom.hρZ, hQ.idxh⟩
  k := ⟨Q.whole.k.hom.ρ, Q.off.k.hom.ρ, Q.whole.k.hom.hρZ, Q.off.k.hom.hρZ, hQ.idxk⟩
  idx_whole := hQ.idxw
  idx_off := hQ.idxo

omit [CharZero K] in
theorem cubeCovOf_chain : (cubeCovOf Q hQ).chain = Q.divisorSupport := rfl

end GenericCube

section CubeSide

open QcrGysinBTDivisorRoof

theorem fixedComm : CubeComm fixedCube where
  sf := homOfLE_sq (Ov_le 1) W10 O10 (Ov_le 0)
  sg := homOfLE_sq (Ov_le 2) W20 O20 (Ov_le 0)
  sh := homOfLE_sq (Ov_le 3) W31 O31 (Ov_le 1)
  sk := homOfLE_sq (Ov_le 3) W32 O32 (Ov_le 2)
  cg := homOfLE_sq W31 W10 W32 W20
  cgV := homOfLE_sq O31 O10 O32 O20
  idxf := (face (v := 0) (w := 1) le_sup_left).index_comm.symm
  idxg := (face (v := 0) (w := 2) le_sup_right).index_comm.symm
  idxh := (face (v := 1) (w := 3) inf_le_left).index_comm.symm
  idxk := (face (v := 2) (w := 3) inf_le_right).index_comm.symm
  idxw := divisorSquare.index_comm
  idxo := complementSquare.index_comm

/-- The square of divisor pairs of the fixed cube. -/
def cubeGSq : GSq GenericField := cubeGSqOf fixedCube fixedComm

/-- The divisor covers of the fixed cube. -/
def cubeCov : cubeGSq.Cov := cubeCovOf fixedCube fixedComm

theorem cubeCov_chain : cubeCov.chain = fixedCube.divisorSupport :=
  cubeCovOf_chain fixedCube fixedComm

/-- The divisor vertices of the fixed cube are opens of the hypersurface. -/
def cubeEmb : Emb sAmbientXL cubeGSq where
  aY := (Wv 0).ι
  aV := (Ov 0).ι
  bY := (Wv 1).ι
  bV := (Ov 1).ι
  cY := (Wv 2).ι
  cV := (Ov 2).ι
  dY := (Wv 3).ι
  dV := (Ov 3).ι
  oaY := inferInstanceAs (IsOpenImmersion (Wv 0).ι)
  oaV := inferInstanceAs (IsOpenImmersion (Ov 0).ι)
  obY := inferInstanceAs (IsOpenImmersion (Wv 1).ι)
  obV := inferInstanceAs (IsOpenImmersion (Ov 1).ι)
  ocY := inferInstanceAs (IsOpenImmersion (Wv 2).ι)
  ocV := inferInstanceAs (IsOpenImmersion (Ov 2).ι)
  odY := inferInstanceAs (IsOpenImmersion (Wv 3).ι)
  odV := inferInstanceAs (IsOpenImmersion (Ov 3).ι)
  saY := rfl
  saV := rfl
  sbY := rfl
  sbV := rfl
  scY := rfl
  scV := rfl
  sdY := rfl
  sdV := rfl
  jA := Scheme.homOfLE_ι _ (Ov_le 0)
  jB := Scheme.homOfLE_ι _ (Ov_le 1)
  jC := Scheme.homOfLE_ι _ (Ov_le 2)
  jD := Scheme.homOfLE_ι _ (Ov_le 3)
  fY := Scheme.homOfLE_ι _ W10
  fV := Scheme.homOfLE_ι _ O10
  gY := Scheme.homOfLE_ι _ W20
  gV := Scheme.homOfLE_ι _ O20
  hY := Scheme.homOfLE_ι _ W31
  hV := Scheme.homOfLE_ι _ O31
  kY := Scheme.homOfLE_ι _ W32
  kV := Scheme.homOfLE_ι _ O32

end CubeSide

section CubeMV

open QcrGysinBTDivisorRoofClose (Core.Cube cohomCast cohomRepr mvNine mvNineAt_def liftMap_apply
  canonicalEquiv_apply canonicalEquiv_symm_apply)

attribute [local irreducible] pullbackChainMap

variable {K : Type} [Field K] [CharZero K]

omit [CharZero K] in
theorem cohomCast_rfl (C : KComplex K) (n : ℤ)
    (x : QcrGysinBTDivisorRoofClose.Cohom C n) : cohomCast (rfl : C = C) n x = x := rfl

omit [CharZero K] in
theorem cohomCast_rfl_symm (C : KComplex K) (n : ℤ)
    (x : QcrGysinBTDivisorRoofClose.Cohom C n) : (cohomCast (rfl : C = C) n).symm x = x := rfl

omit [CharZero K] in
private theorem cube_mv_core
    {S₁ S₂ : KChainSquare K} (hS : S₁ = S₂)
    (h₁ : S₁.comparison.IsQuasiIso) (h₂ : S₂.comparison.IsQuasiIso)
    {VA VD : Type} [AddCommGroup VA] [Module K VA] [AddCommGroup VD] [Module K VD]
    (eA₁ : S₁.A.H 10 ≃ₗ[K] VA) (eD₁ : S₁.D.H 9 ≃ₗ[K] VD)
    (eA₂ : S₂.A.H (9 + 1) ≃ₗ[K] VA) (eD₂ : S₂.D.H 9 ≃ₗ[K] VD)
    (heA : HEq eA₁ eA₂) (heD : HEq eD₁ eD₂) (y : VD) :
    QcrGysinBTDivisorRoofClose.canonicalEquiv S₁.A 10 VA eA₁
      (QcrGysinBTDivisorRoofClose.mvNineAt S₁ h₁ S₁.A S₁.D rfl rfl
        ((QcrGysinBTDivisorRoofClose.canonicalEquiv S₁.D 9 VD eD₁).symm y)) =
    eA₂ (mayerVietorisConnecting S₂ h₂ 9 (eD₂.symm y)) := by
  subst hS
  have h10 : (9 + 1 : ℤ) = 10 := rfl
  cases heA; cases heD
  rw [mvNineAt_def]
  dsimp only
  rw [cohomCast_rfl, cohomCast_rfl_symm, mvNine, liftMap_apply,
    canonicalEquiv_apply, Equiv.apply_symm_apply, canonicalEquiv_symm_apply,
    Equiv.apply_symm_apply]

omit [CharZero K] in
/-- The ordinary boundary of a cube is the Mayer--Vietoris boundary of its presented square. -/
theorem cube_mv_of (Q : Core.Cube K) (hQ : CubeComm Q)
    (hD : Q.divisorSupport.comparison.IsQuasiIso)
    (hT : (cubeCovOf Q hQ).chain.comparison.IsQuasiIso) (y : Q.d.DivisorClass 9) :
    Q.a.divisorEquiv 10 (Q.ordinaryConnecting hD ((Q.d.divisorEquiv 9).symm y)) =
      covBoundary (cubeCovOf Q hQ) hT ⟨Q.whole.A.data.covZ⟩ ⟨Q.off.A.data.covZ⟩
        ⟨Q.whole.D.data.covZ⟩ ⟨Q.off.D.data.covZ⟩ 9 y :=
  cube_mv_core (cubeCovOf_chain Q hQ).symm hD hT
    (H_dR_support_equiv Q.a.hfZ ⟨Q.whole.A.data.covZ⟩ ⟨Q.off.A.data.covZ⟩
      Q.whole.A.data.covZ Q.off.A.data.covZ Q.a.hom.ρ Q.a.hom.hρZ 10)
    (H_dR_support_equiv Q.d.hfZ ⟨Q.whole.D.data.covZ⟩ ⟨Q.off.D.data.covZ⟩
      Q.whole.D.data.covZ Q.off.D.data.covZ Q.d.hom.ρ Q.d.hom.hρZ 9)
    ((cubeCovOf Q hQ).A.equiv ⟨Q.whole.A.data.covZ⟩ ⟨Q.off.A.data.covZ⟩ (9 + 1))
    ((cubeCovOf Q hQ).D.equiv ⟨Q.whole.D.data.covZ⟩ ⟨Q.off.D.data.covZ⟩ 9)
    (pres_equiv_unbundled_heq Q.a.hfZ Q.whole.A.data.covZ Q.off.A.data.covZ Q.a.hom.ρ Q.a.hom.hρZ
      ⟨Q.whole.A.data.covZ⟩ ⟨Q.off.A.data.covZ⟩ rfl
      (p := (cubeGSqOf Q hQ).pA) rfl ⟨Q.whole.A.data.covZ⟩ ⟨Q.off.A.data.covZ⟩
      (P := (cubeCovOf Q hQ).A) HEq.rfl)
    (pres_equiv_unbundled_heq Q.d.hfZ Q.whole.D.data.covZ Q.off.D.data.covZ Q.d.hom.ρ Q.d.hom.hρZ
      ⟨Q.whole.D.data.covZ⟩ ⟨Q.off.D.data.covZ⟩ rfl
      (p := (cubeGSqOf Q hQ).pD) rfl ⟨Q.whole.D.data.covZ⟩ ⟨Q.off.D.data.covZ⟩
      (P := (cubeCovOf Q hQ).D) HEq.rfl)
    y

end CubeMV

section Assembly

open QcrGysinBTDivisorRoof QcrGysinBTGlobalOuterMVConcrete QcrGysinBTCurveCoverMV

attribute [local implicit_reducible] concreteCoverSystem concreteComplementCoverSystem
attribute [local implicit_reducible] concreteSupportInclusion projectionOpenHom projectionVertex
attribute [local implicit_reducible] vertexOpen AffineOpenCoverSystem.complementSystem
attribute [local irreducible] pullbackChainMap

/-- The concrete and roof squares are isomorphic over the hypersurface. -/
def squareIso : (semGSq concreteSupportExcisionMap).Iso cubeGSq :=
  isoOfEmb concEmb cubeEmb
    ((Scheme.Opens.opensRange_ι (Wv 0)).trans conc_rAY.symm)
    ((Scheme.Opens.opensRange_ι (Ov 0)).trans conc_rAV.symm)
    ((Scheme.Opens.opensRange_ι (Wv 1)).trans conc_rBY.symm)
    ((Scheme.Opens.opensRange_ι (Ov 1)).trans conc_rBV.symm)
    ((Scheme.Opens.opensRange_ι (Wv 2)).trans conc_rCY.symm)
    ((Scheme.Opens.opensRange_ι (Ov 2)).trans conc_rCV.symm)
    ((Scheme.Opens.opensRange_ι (Wv 3)).trans conc_rDY.symm)
    ((Scheme.Opens.opensRange_ι (Ov 3)).trans conc_rDV.symm)

theorem squareIso_A_facY : squareIso.A.eY.hom ≫ concEmb.aY = (Wv 0).ι :=
  isoOfEmb_A_facY concEmb cubeEmb _ _ _ _ _ _ _ _

theorem squareIso_A_facV : squareIso.A.eV.hom ≫ concEmb.aV = (Ov 0).ι :=
  isoOfEmb_A_facV concEmb cubeEmb _ _ _ _ _ _ _ _

theorem squareIso_D_facY : squareIso.D.eY.hom ≫ concEmb.dY = (Wv 3).ι :=
  isoOfEmb_D_facY concEmb cubeEmb _ _ _ _ _ _ _ _

theorem squareIso_D_facV : squareIso.D.eV.hom ≫ concEmb.dV = (Ov 3).ι :=
  isoOfEmb_D_facV concEmb cubeEmb _ _ _ _ _ _ _ _

theorem concrete_sq_qi : (semCov concreteSupportExcisionMap).chain.comparison.IsQuasiIso :=
  sem_comparison concreteSupportExcisionMap
    (systemPair_covers concreteCoverSystem (1, 0) (0, 1))
    (systemPair_covers concreteComplementCoverSystem (1, 0) (0, 1))

theorem cube_sq_qi : cubeCov.chain.comparison.IsQuasiIso :=
  GSq.Cov.comparison_pull (semCov concreteSupportExcisionMap) cubeCov squareIso concrete_sq_qi

theorem cube_sq_qi' : fixedCube.divisorSupport.comparison.IsQuasiIso :=
  cubeCov_chain ▸ cube_sq_qi

theorem cube_mv_unfold (y : fixedCube.d.DivisorClass 9) :
    divisorMVConnecting y =
      fixedCube.a.divisorEquiv 10
        (fixedCube.ordinaryConnecting cube_sq_qi' ((fixedCube.d.divisorEquiv 9).symm y)) := by
  unfold QcrGysinBTDivisorRoofClose.divisorMVConnecting
    QcrGysinBTDivisorRoofClose.Core.Cube.divisorMVConnecting
  rw [mayerVietorisConnecting_shiftTwo cube_sq_qi']

/-- The roof boundary in the presentation language. -/
theorem cube_mv (y : fixedCube.d.DivisorClass 9) :
    divisorMVConnecting y =
      covBoundary cubeCov cube_sq_qi ⟨fixedCube.whole.A.data.covZ⟩
        ⟨fixedCube.off.A.data.covZ⟩ ⟨fixedCube.whole.D.data.covZ⟩
        ⟨fixedCube.off.D.data.covZ⟩ 9 y :=
  (cube_mv_unfold y).trans (cube_mv_of fixedCube fixedComm cube_sq_qi' cube_sq_qi y)

/-- The concrete boundary lift is carried to the concrete boundary. -/
theorem lift_spec (x : CurveOverlapSupport hOff) :
    curveGlobalToConcrete (concreteBoundaryLift x) = concreteCurveBoundary x :=
  curveGlobalToConcrete.apply_symm_apply (concreteCurveBoundary x)

theorem concreteCurveBoundary_def :
    concreteCurveBoundary =
      (supportedMayerVietorisConnecting concreteSupportExcisionMap
        (systemPair_covers concreteCoverSystem (1, 0) (0, 1))
        (systemPair_covers concreteComplementCoverSystem (1, 0) (0, 1)) 9).comp
        curveOverlapToConcrete.toLinearMap := rfl

/-- The concrete boundary in the presentation language. -/
theorem concrete_mv (x : CurveOverlapSupport hOff) :
    concreteCurveBoundary x =
      covBoundary (semCov concreteSupportExcisionMap) concrete_sq_qi
        ⟨(systemExcisionQuad concreteCoverSystem (1, 0) (0, 1)).CovX⟩
        ⟨(systemExcisionQuad concreteComplementCoverSystem (1, 0) (0, 1)).CovX⟩
        ⟨(systemExcisionQuad concreteCoverSystem (1, 0) (0, 1)).CovUV⟩
        ⟨(systemExcisionQuad concreteComplementCoverSystem (1, 0) (0, 1)).CovUV⟩ 9
        (curveOverlapToConcrete x) :=
  (DFunLike.congr_fun concreteCurveBoundary_def x).trans
    ((LinearMap.comp_apply _ _ x).trans
      (sem_mv concreteSupportExcisionMap
        (systemPair_covers concreteCoverSystem (1, 0) (0, 1))
        (systemPair_covers concreteComplementCoverSystem (1, 0) (0, 1)) concrete_sq_qi 9
        (curveOverlapToConcrete x)))

/-- The two transports of the curve overlap agree. -/
theorem overlap_transport (x : CurveOverlapSupport hOff) :
    ((semCov concreteSupportExcisionMap).D.pullMor squareIso.D).can
        ⟨(systemExcisionQuad concreteCoverSystem (1, 0) (0, 1)).CovUV⟩
        ⟨(systemExcisionQuad concreteComplementCoverSystem (1, 0) (0, 1)).CovUV⟩
        ⟨fixedCube.whole.D.data.covZ⟩ ⟨fixedCube.off.D.data.covZ⟩ 9
        (curveOverlapToConcrete x) = curveOverlapToRoof x := by
  obtain ⟨P₁, Q₁, a₁, m₁, ⟨h₁, h₁V⟩, e₁⟩ := overlapToConcrete_can x
  obtain ⟨P₂, Q₂, a₂, m₂, ⟨h₂, h₂V⟩, e₂⟩ := overlapToRoof_can x
  refine (congrArg _ e₁).trans ?_
  refine Eq.trans ?_ e₂.symm
  refine (((semCov concreteSupportExcisionMap).D.pullMor squareIso.D).can_eq
    (Q₁.pullMor squareIso.D) _ _ _ _ 9 _).trans ?_
  refine (m₁.can_comp (Q₁.pullMor squareIso.D) _ _ _ _ _ _ 9 x).symm.trans ?_
  exact can_eq_of_mono (m₁.comp (Q₁.pullMor squareIso.D)) m₂ X₀₁.ι
    (curveOverlapOff.ι ≫ X₀₁.ι)
    ((Category.assoc _ _ _).trans ((congrArg (squareIso.D.eY.hom ≫ ·) h₁).trans
      (squareIso_D_facY.trans h₂.symm)))
    ((Category.assoc _ _ _).trans
      ((congrArg (squareIso.D.eV.hom ≫ ·) (h₁V.trans concEmb.jD)).trans
        (squareIso_D_facV.trans ((Scheme.homOfLE_ι ambientXL (Ov_le 3)).symm.trans h₂V.symm))))
    _ _ _ _ 9 x

/-- The global transport to the roof's union vertex is canonical. -/
theorem global_transport (z : CurveGlobalSupport) :
    ∃ (P : Pres (openPair sAmbientXL U_C)) (Q : Pres (pairZ fixedCube.a))
      (a : (openPair sAmbientXL U_C).Hom (pairZ fixedCube.a)) (m : P.Mor Q a),
      (a.g = (Wv 0).ι ∧ a.gV ≫ U_C.ι = (Ov 0).ι) ∧
      ((semCov concreteSupportExcisionMap).A.pullMor squareIso.A).can
        ⟨(systemExcisionQuad concreteCoverSystem (1, 0) (0, 1)).CovX⟩
        ⟨(systemExcisionQuad concreteComplementCoverSystem (1, 0) (0, 1)).CovX⟩
        ⟨fixedCube.whole.A.data.covZ⟩ ⟨fixedCube.off.A.data.covZ⟩ 10
        (curveGlobalToConcrete z) =
      m.can hAmbient hUC ⟨fixedCube.whole.A.data.covZ⟩ ⟨fixedCube.off.A.data.covZ⟩ 10 z := by
  obtain ⟨P, Q, m, e⟩ := globalToConcrete_can z
  refine ⟨P, Q.pull squareIso.A, _, m.comp (Q.pullMor squareIso.A), ⟨?_, ?_⟩, ?_⟩
  · exact squareIso_A_facY
  · exact (Category.assoc _ _ _).trans
      ((congrArg (squareIso.A.eV.hom ≫ ·)
        (Scheme.homOfLE_ι ambientXL (inf_le_left : U_C ⊓ N_X ≤ U_C))).trans squareIso_A_facV)
  · refine (congrArg _ e).trans ?_
    refine (((semCov concreteSupportExcisionMap).A.pullMor squareIso.A).can_eq
      (Q.pullMor squareIso.A) _ _ _ _ 10 _).trans ?_
    exact (m.can_comp (Q.pullMor squareIso.A) _ _ _ _ _ _ 10 z).symm

/-- The roof's divisor boundary is the canonical image of the concrete boundary lift. -/
theorem divisor_mv_can (x : CurveOverlapSupport hOff) :
    ∃ (P : Pres (openPair sAmbientXL U_C)) (Q : Pres (pairZ fixedCube.a))
      (a : (openPair sAmbientXL U_C).Hom (pairZ fixedCube.a)) (m : P.Mor Q a),
      (a.g = (Wv 0).ι ∧ a.gV ≫ U_C.ι = (Ov 0).ι) ∧
      divisorMVConnecting (curveOverlapToRoof x) =
        m.can hAmbient hUC ⟨fixedCube.whole.A.data.covZ⟩ ⟨fixedCube.off.A.data.covZ⟩ 10
          (concreteBoundaryLift x) := by
  obtain ⟨P, Q, a, m, hm, e⟩ := global_transport (concreteBoundaryLift x)
  refine ⟨P, Q, a, m, hm, Eq.trans ?_ e⟩
  refine Eq.trans ?_ (congrArg _ ((concrete_mv x).symm.trans (lift_spec x).symm))
  refine (cube_mv (curveOverlapToRoof x)).trans ?_
  refine (congrArg (fun y => covBoundary cubeCov cube_sq_qi ⟨fixedCube.whole.A.data.covZ⟩
    ⟨fixedCube.off.A.data.covZ⟩ ⟨fixedCube.whole.D.data.covZ⟩
    ⟨fixedCube.off.D.data.covZ⟩ 9 y) (overlap_transport x).symm).trans ?_
  exact covBoundary_pull (semCov concreteSupportExcisionMap) cubeCov squareIso concrete_sq_qi
    cube_sq_qi _ _ _ _ _ _ _ _ 9 (curveOverlapToConcrete x)

end Assembly

end MVB

namespace GysinA

open QcrGysinBTDivisorRoof QcrGysinBTDivisorRoofClose QcrHypersurfaceResidue

section Generic

variable {K : Type} [CommRing K]

section Fibers

attribute [local semireducible] KComplex.fib KComplex.fibMap KComplex.fibProj

/-- Transposed fiber maps are natural for a map of squares. -/
theorem transpose_natural {S T : KChainSquare K} (j : S.Map T) :
    (KComplex.fibMap T.f T.k T.comm.symm).comp (KComplex.fibMap j.a j.c j.comm_g.symm) =
      (KComplex.fibMap j.b j.d j.comm_h.symm).comp (KComplex.fibMap S.f S.k S.comm.symm) := by
  apply KChainMap.ext
  intro n
  exact LinearMap.ext fun x => Prod.ext
    (LinearMap.congr_fun (congrArg (fun f => f.f n) j.comm_f.symm) x.1)
    (LinearMap.congr_fun (congrArg (fun f => f.f (n - 1)) j.comm_k.symm) x.2)

/-- Double-fiber projection commutes with the transposed fiber maps. -/
theorem projection_transpose {S T : KChainSquare K} (j : S.Map T) :
    (doubleFiberProjection j.b j.d S.h T.h j.comm_h).comp
        (KComplex.fibMap j.fiber.f j.fiber.k j.fiber.comm.symm) =
      (KComplex.fibMap S.f S.k S.comm.symm).comp
        (doubleFiberProjection j.a j.c S.g T.g j.comm_g) := by
  apply KChainMap.ext
  intro n
  exact LinearMap.ext fun _ => rfl

end Fibers

section Shift

attribute [local semireducible] KChainMap.mapH

/-- The degree-ten shift transport is natural. -/
theorem shiftTwoEquivTen_natural {C D : KComplex K} (φ : KChainMap C D)
    (x : (shiftTwo C).H 12) :
    shiftTwoEquivTen D ((shiftTwoMap φ).mapH 12 x) = φ.mapH 10 (shiftTwoEquivTen C x) := by
  induction x using Submodule.Quotient.induction_on with
  | H x => rfl

end Shift

section Squares

/-- A commuting square of chain maps commutes on cohomology classes. -/
theorem mapH_sq {A B C D : KComplex K} {a : KChainMap A B} {b : KChainMap B D}
    {c : KChainMap A C} {d : KChainMap C D} (h : b.comp a = d.comp c) (n : ℤ) (x : A.H n) :
    b.mapH n (a.mapH n x) = d.mapH n (c.mapH n x) :=
  ((LinearMap.comp_apply (b.mapH n) (a.mapH n) x).symm.trans
    ((LinearMap.congr_fun (KChainMap.mapH_comp b a n) x).symm.trans
      ((LinearMap.congr_fun (congrArg (fun φ => φ.mapH n) h) x).trans
        (LinearMap.congr_fun (KChainMap.mapH_comp d c n) x)))).trans
    (LinearMap.comp_apply (d.mapH n) (c.mapH n) x)

end Squares

section Linear

variable {CZ CM CZ' CM' HZ HM : Type*}
variable [AddCommGroup CZ] [Module K CZ] [AddCommGroup CM] [Module K CM]
variable [AddCommGroup CZ'] [Module K CZ'] [AddCommGroup CM'] [Module K CM']
variable [AddCommGroup HZ] [Module K HZ] [AddCommGroup HM] [Module K HM]

/-- A map conjugate to a cover-level map, evaluated on a cover-level class. -/
theorem conj_apply (eM : CM ≃ₗ[K] HM) (eZ : CZ ≃ₗ[K] HZ) (s : CZ →ₗ[K] CM) (G : HZ →ₗ[K] HM)
    (hG : G = eM.toLinearMap.comp (s.comp eZ.symm.toLinearMap)) (x : CZ) :
    G (eZ x) = eM (s x) :=
  (LinearMap.congr_fun hG (eZ x)).trans
    (congrArg (fun y => eM (s y)) (eZ.symm_apply_apply x))

/-- A commuting square of linear maps, evaluated on an element. -/
theorem sq_apply (φM : CM →ₗ[K] CM') (s : CZ →ₗ[K] CM) (s' : CZ' →ₗ[K] CM')
    (φZ : CZ →ₗ[K] CZ') (h : φM.comp s = s'.comp φZ) (x : CZ) :
    φM (s x) = s' (φZ x) :=
  LinearMap.congr_fun h x

end Linear

end Generic

section CoreSquare

attribute [local irreducible] SmoothDivisorData.incl1 SmoothDivisorData.logComplex
attribute [local irreducible] SmoothDivisorData.logBicomplex SmoothDivisorData.fibResMap
attribute [local irreducible] pullbackChainMap SmoothDivisorHom.logPullback
attribute [local irreducible] doubleFiberProjection
attribute [local irreducible] SmoothDivisorData.shift2Z SmoothDivisorHom.shift2ZPullback shiftTwo

variable {K : Type} [Field K] [CharZero K] (Q : Core.Square K)

/-- Restriction of ambient support fibers along a square of models. -/
def ambientFiberMap : KChainMap (KComplex.fib (ambientRestriction Q.g.hom))
    (KComplex.fib (ambientRestriction Q.h.hom)) :=
  KComplex.fibMap (ambientRestriction Q.f.hom) (ambientRestriction Q.k.hom) Q.ambient.comm.symm

/-- Restriction of divisor support fibers along a square of models. -/
def divisorFiberMap : KChainMap (KComplex.fib (divisorRestriction Q.g.hom))
    (KComplex.fib (divisorRestriction Q.h.hom)) :=
  KComplex.fibMap (divisorRestriction Q.f.hom) (divisorRestriction Q.k.hom) Q.divisor.comm.symm

/-- Restriction of shifted divisor support fibers along a square of models. -/
def shiftedFiberMap : KChainMap (KComplex.fib Q.g.hom.shift2ZPullback)
    (KComplex.fib Q.h.hom.shift2ZPullback) :=
  KComplex.fibMap Q.f.hom.shift2ZPullback Q.k.hom.shift2ZPullback Q.shifted.comm.symm

/-- The transposed fiber map on logarithmic support fibers. -/
def logTranspose : KChainMap (KComplex.fib (logSupportRestriction Q.g.hom))
    (KComplex.fib (logSupportRestriction Q.h.hom)) :=
  KComplex.fibMap Q.inclusion.fiber.f Q.inclusion.fiber.k Q.inclusion.fiber.comm.symm

theorem residue_sq :
    (shiftedFiberMap Q).comp (supportedResidueChain Q.g.hom) =
      (supportedResidueChain Q.h.hom).comp (logTranspose Q) :=
  transpose_natural Q.residue

omit [CharZero K] in
theorem projection_sq :
    (doubleFiberProjection Q.B.data.incl1 Q.D.data.incl1 (ambientRestriction Q.h.hom)
        Q.h.hom.logPullback Q.h.hom.incl1_natural).comp (logTranspose Q) =
      (ambientFiberMap Q).comp (doubleFiberProjection Q.A.data.incl1 Q.C.data.incl1
        (ambientRestriction Q.g.hom) Q.g.hom.logPullback Q.g.hom.incl1_natural) :=
  projection_transpose Q.inclusion

omit [CharZero K] in
theorem shift_sq :
    Q.h.fiberShift.comp (shiftedFiberMap Q) =
      (shiftTwoMap (divisorFiberMap Q)).comp Q.g.fiberShift :=
  Q.fiberShift_natural

omit [CharZero K] in
theorem shiftedEquiv_transpose (x : (KComplex.fib Q.g.hom.shift2ZPullback).H 12) :
    shiftedDivisorSupportEquiv Q.h.hom ((shiftedFiberMap Q).mapH 12 x) =
      (divisorFiberMap Q).mapH 10 (shiftedDivisorSupportEquiv Q.g.hom x) :=
  (Q.h.fiberShift_ten ((shiftedFiberMap Q).mapH 12 x)).symm.trans
    ((congrArg (shiftTwoEquivTen (KComplex.fib (divisorRestriction Q.h.hom)))
      (mapH_sq (shift_sq Q) 12 x)).trans
      ((shiftTwoEquivTen_natural (divisorFiberMap Q) (Q.g.fiberShift.mapH 12 x)).trans
        (congrArg ((divisorFiberMap Q).mapH 10) (Q.g.fiberShift_ten x))))

private theorem gysin_log_abstract
    {LM₁ LM₂ SD₁ SD₂ DZ₁ DZ₂ AM₁ AM₂ : Type*}
    (res₁ : LM₁ → SD₁) (res₂ : LM₂ → SD₂) (lT : LM₁ → LM₂)
    (sh₁ : SD₁ → DZ₁) (sh₂ : SD₂ → DZ₂) (sF : SD₁ → SD₂)
    (dF : DZ₁ → DZ₂) (aF : AM₁ → AM₂) (pr₁ : LM₁ → AM₁) (pr₂ : LM₂ → AM₂)
    (g₁ : DZ₁ → AM₁) (g₂ : DZ₂ → AM₂)
    (hg₁ : ∀ w, g₁ (sh₁ (res₁ w)) = pr₁ w) (hg₂ : ∀ w, g₂ (sh₂ (res₂ w)) = pr₂ w)
    (hpr : ∀ w, pr₂ (lT w) = aF (pr₁ w)) (hres : ∀ w, sF (res₁ w) = res₂ (lT w))
    (hsh : ∀ x, sh₂ (sF x) = dF (sh₁ x)) (w : LM₁) :
    aF (g₁ (sh₁ (res₁ w))) = g₂ (dF (sh₁ (res₁ w))) :=
  (congrArg aF (hg₁ w)).trans ((hpr w).symm.trans ((hg₂ (lT w)).symm.trans
    ((congrArg (fun v => g₂ (sh₂ v)) (hres w).symm).trans (congrArg g₂ (hsh (res₁ w))))))

private theorem gysin_surj_abstract
    {LM SD DZ DZ' AM₁ AM₂ : Type*}
    (res : LM → SD) (sh : SD ≃ DZ) (dF : DZ → DZ') (aF : AM₁ → AM₂)
    (g₁ : DZ → AM₁) (g₂ : DZ' → AM₂)
    (hres : Function.Surjective res)
    (hlog : ∀ w, aF (g₁ (sh (res w))) = g₂ (dF (sh (res w)))) (y : DZ) :
    aF (g₁ y) = g₂ (dF y) := by
  obtain ⟨w, hw⟩ := hres (sh.symm y)
  have hy : sh (res w) = y := (congrArg sh hw).trans (sh.apply_symm_apply y)
  rw [← hy]
  exact hlog w

/-- The cover-level square on logarithmic representatives. -/
theorem gysinCover_square_log (w : (KComplex.fib (logSupportRestriction Q.g.hom)).H 12) :
    (ambientFiberMap Q).mapH 12
        (supportedGysinCover Q.g.hom (shiftedDivisorSupportEquiv Q.g.hom
          ((supportedResidueChain Q.g.hom).mapH 12 w))) =
      supportedGysinCover Q.h.hom
        ((divisorFiberMap Q).mapH 10 (shiftedDivisorSupportEquiv Q.g.hom
            ((supportedResidueChain Q.g.hom).mapH 12 w))) :=
  gysin_log_abstract
    ((supportedResidueChain Q.g.hom).mapH 12) ((supportedResidueChain Q.h.hom).mapH 12)
    ((logTranspose Q).mapH 12)
    (shiftedDivisorSupportEquiv Q.g.hom) (shiftedDivisorSupportEquiv Q.h.hom)
    ((shiftedFiberMap Q).mapH 12) ((divisorFiberMap Q).mapH 10) ((ambientFiberMap Q).mapH 12)
    ((doubleFiberProjection Q.A.data.incl1 Q.C.data.incl1
      (ambientRestriction Q.g.hom) Q.g.hom.logPullback Q.g.hom.incl1_natural).mapH 12)
    ((doubleFiberProjection Q.B.data.incl1 Q.D.data.incl1
      (ambientRestriction Q.h.hom) Q.h.hom.logPullback Q.h.hom.incl1_natural).mapH 12)
    (supportedGysinCover Q.g.hom) (supportedGysinCover Q.h.hom)
    (supportedGysinCover_residue Q.g.hom) (supportedGysinCover_residue Q.h.hom)
    (mapH_sq (projection_sq Q) 12) (mapH_sq (residue_sq Q) 12)
    (shiftedEquiv_transpose Q) w

/-- Supported Gysin on covers commutes with restriction along a square of models. -/
theorem gysinCover_square (y : (KComplex.fib (divisorRestriction Q.g.hom)).H 10) :
    (ambientFiberMap Q).mapH 12 (supportedGysinCover Q.g.hom y) =
      supportedGysinCover Q.h.hom ((divisorFiberMap Q).mapH 10 y) :=
  gysin_surj_abstract ((supportedResidueChain Q.g.hom).mapH 12)
    (shiftedDivisorSupportEquiv Q.g.hom).toEquiv ((divisorFiberMap Q).mapH 10)
    ((ambientFiberMap Q).mapH 12) (supportedGysinCover Q.g.hom) (supportedGysinCover Q.h.hom)
    ((supportedResidueChain_isQuasiIso Q.g.hom) 12).2 (gysinCover_square_log Q) y

/-- The cover-level square as an identity of linear maps. -/
theorem gysinCover_square_fun :
    ((ambientFiberMap Q).mapH 12).comp (supportedGysinCover Q.g.hom) =
      (supportedGysinCover Q.h.hom).comp ((divisorFiberMap Q).mapH 10) :=
  LinearMap.ext fun y => (LinearMap.comp_apply _ _ y).trans
    ((gysinCover_square Q y).trans (LinearMap.comp_apply _ _ y).symm)

/-- The cover-level square of an unbundled square of models. -/
def CoverSquare {A B C D : Core.Model K}
    (f : Core.Hom A B) (g : Core.Hom A C) (h : Core.Hom B D) (k : Core.Hom C D) : Prop :=
  ∀ (pM : (ambientRestriction h.hom).comp (ambientRestriction f.hom) =
      (ambientRestriction k.hom).comp (ambientRestriction g.hom))
    (pZ : (divisorRestriction h.hom).comp (divisorRestriction f.hom) =
      (divisorRestriction k.hom).comp (divisorRestriction g.hom)),
    ((KComplex.fibMap (ambientRestriction f.hom) (ambientRestriction k.hom) pM).mapH 12).comp
        (supportedGysinCover g.hom) =
      (supportedGysinCover h.hom).comp
        ((KComplex.fibMap (divisorRestriction f.hom) (divisorRestriction k.hom) pZ).mapH 10)

theorem coverSquare : CoverSquare Q.f Q.g Q.h Q.k :=
  fun _ _ => gysinCover_square_fun Q

omit [CharZero K] in
/-- Geometric and index commutation give the three strict faces of a square. -/
theorem faces_of_comm {A B C D : Core.Model K}
    (f : Core.Hom A B) (g : Core.Hom A C) (h : Core.Hom B D) (k : Core.Hom C D)
    (hM : h.fM ≫ f.fM = k.fM ≫ g.fM) (hU : h.fU ≫ f.fU = k.fU ≫ g.fU)
    (hZ : h.fZ ≫ f.fZ = k.fZ ≫ g.fZ)
    (hidx : f.hom.ρ ∘ h.hom.ρ = g.hom.ρ ∘ k.hom.ρ) (v : Fin 3) :
    Core.SquareFaceProp A B C D f g h k v := by
  fin_cases v
  · exact (pullbackChainMap_square f.hfM g.hfM h.hfM k.hfM hM
      A.data.covM B.data.covM C.data.covM D.data.covM
      f.hom.ρ f.hom.hρM g.hom.ρ g.hom.hρM h.hom.ρ h.hom.hρM k.hom.ρ k.hom.hρM hidx).symm
  · refine square_comm_of_embedding f.hom.logPullback g.hom.logPullback
      h.hom.logPullback k.hom.logPullback
      A.data.incl2 B.data.incl2 C.data.incl2 D.data.incl2
      (pullbackChainMap f.hfU B.data.covU A.data.covU f.hom.ρ f.hom.hρU)
      (pullbackChainMap g.hfU C.data.covU A.data.covU g.hom.ρ g.hom.hρU)
      (pullbackChainMap h.hfU D.data.covU B.data.covU h.hom.ρ h.hom.hρU)
      (pullbackChainMap k.hfU D.data.covU C.data.covU k.hom.ρ k.hom.hρU)
      f.hom.incl2_natural g.hom.incl2_natural h.hom.incl2_natural k.hom.incl2_natural
      ?_ (incl2_injective D.data)
    exact (pullbackChainMap_square f.hfU g.hfU h.hfU k.hfU hU
      A.data.covU B.data.covU C.data.covU D.data.covU
      f.hom.ρ f.hom.hρU g.hom.ρ g.hom.hρU h.hom.ρ h.hom.hρU k.hom.ρ k.hom.hρU hidx).symm
  · exact (pullbackChainMap_square f.hfZ g.hfZ h.hfZ k.hfZ hZ
      A.data.covZ B.data.covZ C.data.covZ D.data.covZ
      f.hom.ρ f.hom.hρZ g.hom.ρ g.hom.hρZ h.hom.ρ h.hom.hρZ k.hom.ρ k.hom.hρZ hidx).symm

end CoreSquare

section Canonical

attribute [local semireducible] supportedDivisorGysin
attribute [local irreducible] pullbackChainMap

variable {K : Type} [Field K] [CharZero K]

/-- Restriction of divisor pairs along a commuting square of models. -/
def homZ {A B C D : Core.Model K}
    (f : Core.Hom A B) (g : Core.Hom A C) (h : Core.Hom B D) (k : Core.Hom C D)
    (hZ : h.fZ ≫ f.fZ = k.fZ ≫ g.fZ) : (pairZ g).Hom (pairZ h) :=
  ⟨f.fZ, k.fZ, f.hfZ, k.hfZ, hZ⟩

/-- Restriction of ambient pairs along a commuting square of models. -/
def homM {A B C D : Core.Model K}
    (f : Core.Hom A B) (g : Core.Hom A C) (h : Core.Hom B D) (k : Core.Hom C D)
    (hM : h.fM ≫ f.fM = k.fM ≫ g.fM) : (pairM g).Hom (pairM h) :=
  ⟨f.fM, k.fM, f.hfM, k.hfM, hM⟩

/-- The divisor presentation morphism of a commuting square of models. -/
def morZ {A B C D : Core.Model K}
    (f : Core.Hom A B) (g : Core.Hom A C) (h : Core.Hom B D) (k : Core.Hom C D)
    (hZ : h.fZ ≫ f.fZ = k.fZ ≫ g.fZ)
    (hidx : f.hom.ρ ∘ h.hom.ρ = g.hom.ρ ∘ k.hom.ρ) :
    (presZ g).Mor (presZ h) (homZ f g h k hZ) :=
  ⟨f.hom.ρ, k.hom.ρ, f.hom.hρZ, k.hom.hρZ, hidx.symm⟩

/-- The ambient presentation morphism of a commuting square of models. -/
def morM {A B C D : Core.Model K}
    (f : Core.Hom A B) (g : Core.Hom A C) (h : Core.Hom B D) (k : Core.Hom C D)
    (hM : h.fM ≫ f.fM = k.fM ≫ g.fM)
    (hidx : f.hom.ρ ∘ h.hom.ρ = g.hom.ρ ∘ k.hom.ρ) :
    (presM g).Mor (presM h) (homM f g h k hM) :=
  ⟨f.hom.ρ, k.hom.ρ, f.hom.hρM, k.hom.hρM, hidx.symm⟩

omit [CharZero K] in
private theorem gysin_can_kcomplex
    {CZ₁ CZ₂ CM₁ CM₂ CZ₁' CZ₂' CM₁' CM₂' : KComplex K}
    (hZ₁ : CZ₁ = CZ₁') (hZ₂ : CZ₂ = CZ₂') (hM₁ : CM₁ = CM₁') (hM₂ : CM₂ = CM₂')
    {fZ : KChainMap CZ₁ CZ₂} {fZ' : KChainMap CZ₁' CZ₂'} (hfZ : HEq fZ fZ')
    {fM : KChainMap CM₁ CM₂} {fM' : KChainMap CM₁' CM₂'} (hfM : HEq fM fM')
    {HZ₁ HZ₂ HM₁ HM₂ : Type}
    [AddCommGroup HZ₁] [Module K HZ₁] [AddCommGroup HZ₂] [Module K HZ₂]
    [AddCommGroup HM₁] [Module K HM₁] [AddCommGroup HM₂] [Module K HM₂]
    (eZ₁ : CZ₁.H 10 ≃ₗ[K] HZ₁) (eZ₁' : CZ₁'.H 10 ≃ₗ[K] HZ₁) (heZ₁ : HEq eZ₁ eZ₁')
    (eZ₂ : CZ₂.H 10 ≃ₗ[K] HZ₂) (eZ₂' : CZ₂'.H 10 ≃ₗ[K] HZ₂) (heZ₂ : HEq eZ₂ eZ₂')
    (eM₁ : CM₁.H 12 ≃ₗ[K] HM₁) (eM₁' : CM₁'.H 12 ≃ₗ[K] HM₁) (heM₁ : HEq eM₁ eM₁')
    (eM₂ : CM₂.H 12 ≃ₗ[K] HM₂) (eM₂' : CM₂'.H 12 ≃ₗ[K] HM₂) (heM₂ : HEq eM₂ eM₂')
    (s₁ : CZ₁'.H 10 →ₗ[K] CM₁'.H 12) (s₂ : CZ₂'.H 10 →ₗ[K] CM₂'.H 12)
    (hsq : (fM'.mapH 12).comp s₁ = s₂.comp (fZ'.mapH 10))
    (z : HZ₁) :
    eM₂ (fM.mapH 12 (eM₁.symm ((eM₁'.toLinearMap.comp (s₁.comp eZ₁'.symm.toLinearMap)) z))) =
      (eM₂'.toLinearMap.comp (s₂.comp eZ₂'.symm.toLinearMap))
        (eZ₂ (fZ.mapH 10 (eZ₁.symm z))) := by
  subst hZ₁; subst hZ₂; subst hM₁; subst hM₂
  cases hfZ; cases hfM; cases heZ₁; cases heZ₂; cases heM₁; cases heM₂
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  exact congrArg eM₂ (LinearMap.congr_fun hsq (eZ₁.symm z))

/-- Canonical supported Gysin commutes with restriction along a square of models. -/
theorem gysin_can {A B C D : Core.Model K}
    (f : Core.Hom A B) (g : Core.Hom A C) (h : Core.Hom B D) (k : Core.Hom C D)
    (hM : h.fM ≫ f.fM = k.fM ≫ g.fM) (hU : h.fU ≫ f.fU = k.fU ≫ g.fU)
    (hZ : h.fZ ≫ f.fZ = k.fZ ≫ g.fZ)
    (hidx : f.hom.ρ ∘ h.hom.ρ = g.hom.ρ ∘ k.hom.ρ)
    (hA : Nonempty (FinAffineCover A.M)) (hC : Nonempty (FinAffineCover C.M))
    (hAZ : Nonempty (FinAffineCover A.Z)) (hCZ : Nonempty (FinAffineCover C.Z))
    (hB : Nonempty (FinAffineCover B.M)) (hD : Nonempty (FinAffineCover D.M))
    (hBZ : Nonempty (FinAffineCover B.Z)) (hDZ : Nonempty (FinAffineCover D.Z))
    (z : H_dR_support g.hfZ hAZ hCZ 10) :
    (morM f g h k hM hidx).can hA hC hB hD 12 (supportedDivisorGysin g.hom hA hC hAZ hCZ z) =
      supportedDivisorGysin h.hom hB hD hBZ hDZ
        ((morZ f g h k hZ hidx).can hAZ hCZ hBZ hDZ 10 z) := by
  unfold Pres.Mor.can supportedDivisorGysin
  exact gysin_can_kcomplex (rfl : (presZ g).complex = KComplex.fib (divisorRestriction g.hom))
    (rfl : (presZ h).complex = KComplex.fib (divisorRestriction h.hom))
    (rfl : (presM g).complex = KComplex.fib (ambientRestriction g.hom))
    (rfl : (presM h).complex = KComplex.fib (ambientRestriction h.hom))
    (fZ := (morZ f g h k hZ hidx).map)
    (fZ' := KComplex.fibMap (divisorRestriction f.hom) (divisorRestriction k.hom)
      (pullbackChainMap_square f.hfZ g.hfZ h.hfZ k.hfZ hZ
        A.data.covZ B.data.covZ C.data.covZ D.data.covZ
        f.hom.ρ f.hom.hρZ g.hom.ρ g.hom.hρZ h.hom.ρ h.hom.hρZ k.hom.ρ k.hom.hρZ hidx))
    HEq.rfl
    (fM := (morM f g h k hM hidx).map)
    (fM' := KComplex.fibMap (ambientRestriction f.hom) (ambientRestriction k.hom)
      (pullbackChainMap_square f.hfM g.hfM h.hfM k.hfM hM
        A.data.covM B.data.covM C.data.covM D.data.covM
        f.hom.ρ f.hom.hρM g.hom.ρ g.hom.hρM h.hom.ρ h.hom.hρM k.hom.ρ k.hom.hρM hidx))
    HEq.rfl
    ((presZ g).equiv hAZ hCZ 10)
    (H_dR_support_equiv g.hfZ hAZ hCZ A.data.covZ C.data.covZ g.hom.ρ g.hom.hρZ 10)
    (pres_equiv_unbundled_heq g.hfZ A.data.covZ C.data.covZ g.hom.ρ g.hom.hρZ hAZ hCZ rfl
      (p := pairZ g) rfl hAZ hCZ (P := presZ g) HEq.rfl).symm
    ((presZ h).equiv hBZ hDZ 10)
    (H_dR_support_equiv h.hfZ hBZ hDZ B.data.covZ D.data.covZ h.hom.ρ h.hom.hρZ 10)
    (pres_equiv_unbundled_heq h.hfZ B.data.covZ D.data.covZ h.hom.ρ h.hom.hρZ hBZ hDZ rfl
      (p := pairZ h) rfl hBZ hDZ (P := presZ h) HEq.rfl).symm
    ((presM g).equiv hA hC 12)
    (H_dR_support_equiv g.hfM hA hC A.data.covM C.data.covM g.hom.ρ g.hom.hρM 12)
    (pres_equiv_unbundled_heq g.hfM A.data.covM C.data.covM g.hom.ρ g.hom.hρM hA hC rfl
      (p := pairM g) rfl hA hC (P := presM g) HEq.rfl).symm
    ((presM h).equiv hB hD 12)
    (H_dR_support_equiv h.hfM hB hD B.data.covM D.data.covM h.hom.ρ h.hom.hρM 12)
    (pres_equiv_unbundled_heq h.hfM B.data.covM D.data.covM h.hom.ρ h.hom.hρM hB hD rfl
      (p := pairM h) rfl hB hD (P := presM h) HEq.rfl).symm
    (supportedGysinCover g.hom) (supportedGysinCover h.hom)
    (coverSquare (⟨A, B, C, D, f, g, h, k, faces_of_comm f g h k hM hU hZ hidx⟩ : Core.Square K)
      (pullbackChainMap_square f.hfM g.hfM h.hfM k.hfM hM
        A.data.covM B.data.covM C.data.covM D.data.covM
        f.hom.ρ f.hom.hρM g.hom.ρ g.hom.hρM h.hom.ρ h.hom.hρM k.hom.ρ k.hom.hρM hidx)
      (pullbackChainMap_square f.hfZ g.hfZ h.hfZ k.hfZ hZ
        A.data.covZ B.data.covZ C.data.covZ D.data.covZ
        f.hom.ρ f.hom.hρZ g.hom.ρ g.hom.hρZ h.hom.ρ h.hom.hρZ k.hom.ρ k.hom.hρZ hidx))
    z

end Canonical

section UnitLemma

attribute [local semireducible] Sec Sec.commRing Sec.algebra

/-- Two families of pulled-back equations on one cover differ by units. -/
theorem equation_unit (V : ambientP5L.Opens) (CV : FinAffineCover V.toScheme)
    (i₁ i₂ : Fin CV.m → Fin projectiveDivisorCover.m)
    (h₁ : ∀ k, CV.open_ k ≤ V.ι ⁻¹ᵁ projectiveDivisorCover.open_ (i₁ k))
    (h₂ : ∀ k, CV.open_ k ≤ V.ι ⁻¹ᵁ projectiveDivisorCover.open_ (i₂ k))
    {q : ℕ} (α : Fin (q + 1) → Fin CV.m) :
    ∃ u : (Sec (V.ι ≫ sAmbientP5L) (CV.inter α))ˣ,
      QcrHypersurfaceBridge.intersectionEquation (V.ι ≫ sAmbientP5L) CV
          (openDivisorEquation V CV i₁ h₁) α =
        (u : Sec (V.ι ≫ sAmbientP5L) (CV.inter α)) *
          QcrHypersurfaceBridge.intersectionEquation (V.ι ≫ sAmbientP5L) CV
            (openDivisorEquation V CV i₂ h₂) α :=
  QcrHypersurfaceBridge.unit_mul_of_span_singleton_eq
    (QcrHypersurfaceBridge.isSmoothPrincipal_regular
      (QcrHypersurfaceBridge.intersectionEquation_smooth _ CV _
        (openDivisorEquation_smooth V CV i₂ h₂) α))
    ((QcrHypersurfaceBridge.intersectionEquation_ideal _ CV _ (openHypersurfaceMap V).ker
      (openDivisorEquation_ideal V CV i₁ h₁) α).symm.trans
      (QcrHypersurfaceBridge.intersectionEquation_ideal _ CV _ (openHypersurfaceMap V).ker
        (openDivisorEquation_ideal V CV i₂ h₂) α))

end UnitLemma

section Homs

attribute [local semireducible] Sec
attribute [local semireducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local implicit_reducible] projectiveHypersurfaceDivisorData
attribute [local implicit_reducible] projectiveRestrictedDivisorData
attribute [local implicit_reducible] openDivisorData QcrHypersurfaceBridge.divisorFromAffineCover

theorem appLE_congr {X Y : Scheme.{0}} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens) (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) :
    f.appLE U V hf = g.appLE U V hg := by
  subst g
  rfl

theorem pulled_le {V W : ambientP5L.Opens} (h : V ≤ W)
    (CW : FinAffineCover W.toScheme) (CV : FinAffineCover V.toScheme)
    (iW : Fin CW.m → Fin projectiveDivisorCover.m)
    (hiW : ∀ k, CW.open_ k ≤ W.ι ⁻¹ᵁ projectiveDivisorCover.open_ (iW k))
    (r : Fin CV.m → Fin CW.m)
    (hr : ∀ k, CV.open_ k ≤ ambientP5L.homOfLE h ⁻¹ᵁ CW.open_ (r k)) (k : Fin CV.m) :
    CV.open_ k ≤ V.ι ⁻¹ᵁ projectiveDivisorCover.open_ (iW (r k)) := by
  have h₁ := (hr k).trans ((ambientP5L.homOfLE h).preimage_mono (hiW (r k)))
  rw [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι] at h₁
  exact h₁

/-- A cover restriction gives a divisor homomorphism for any retained equation indices. -/
def openHomU {V W : ambientP5L.Opens} (h : V ≤ W)
    (CW : FinAffineCover W.toScheme) (CV : FinAffineCover V.toScheme)
    (iW : Fin CW.m → Fin projectiveDivisorCover.m)
    (iV : Fin CV.m → Fin projectiveDivisorCover.m)
    (hiW : ∀ k, CW.open_ k ≤ W.ι ⁻¹ᵁ projectiveDivisorCover.open_ (iW k))
    (hiV : ∀ k, CV.open_ k ≤ V.ι ⁻¹ᵁ projectiveDivisorCover.open_ (iV k))
    (r : Fin CV.m → Fin CW.m)
    (hr : ∀ k, CV.open_ k ≤ ambientP5L.homOfLE h ⁻¹ᵁ CW.open_ (r k)) :
    SmoothDivisorHom (openDivisorData W CW iW hiW) (openDivisorData V CV iV hiV)
      (fM := ambientP5L.homOfLE h) (fU := openComplementMap h)
      (fZ := ambientXL.homOfLE (ambientToProjective.preimage_mono h))
      (openAmbient_structure h) (openComplement_structure h)
      (openHypersurface_structure h) where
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
      ambientXL.homOfLE (ambientToProjective.preimage_mono h) ⁻¹ᵁ
        openHypersurfaceMap W ⁻¹ᵁ CW.open_ (r k)
    rw [← Scheme.Hom.comp_preimage, openHypersurfaceMap_square h, Scheme.Hom.comp_preimage]
    exact Scheme.Hom.preimage_mono _ (hr k)
  hUnit {q} α := by
    obtain ⟨u, hu⟩ := equation_unit V CV (iW ∘ r) iV (pulled_le h CW CV iW hiW r hr) hiV α
    refine ⟨u, ?_⟩
    refine Eq.trans ?_ hu
    change secPullback (openAmbient_structure h) _
      (secRes (W.ι ≫ sAmbientP5L) (opensInter_le CW.open_ (r ∘ α) 0)
        (openDivisorEquation W CW iW hiW (r (α 0)))) =
      secRes (V.ι ≫ sAmbientP5L) (opensInter_le CV.open_ α 0)
        (openDivisorEquation V CV (iW ∘ r) (pulled_le h CW CV iW hiW r hr) (α 0))
    rw [← openDivisorEquation_natural h CW CV iW (iW ∘ r) hiW (pulled_le h CW CV iW hiW r hr)
      r hr (fun _ => rfl) (α 0)]
    exact (congrArg (fun f => f (openDivisorEquation W CW iW hiW (r (α 0))))
      (secRes_comp_secPullback (openAmbient_structure h)
        (opensInter_le CW.open_ (r ∘ α) 0) (opensInter_le CV.open_ α 0)
        _ (hr (α 0)))).symm

theorem globalComplement_structure (W : ambientP5L.Opens) :
    W.ι.resLE projectiveHypersurfaceComplement
        (W.ι ⁻¹ᵁ projectiveHypersurfaceComplement) le_rfl ≫
        (projectiveHypersurfaceComplement.ι ≫ sAmbientP5L) =
      (W.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι ≫ (W.ι ≫ sAmbientP5L) := by
  rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]

theorem globalHypersurface_square (W : ambientP5L.Opens) :
    (ambientToProjective ⁻¹ᵁ W).ι ≫ ambientToProjective = openHypersurfaceMap W ≫ W.ι :=
  (Scheme.Hom.resLE_comp_ι _ _).symm

/-- Restriction of the global divisor data to an open model, with unit one. -/
def globalHom (W : ambientP5L.Opens) (C : FinAffineCover W.toScheme)
    (idx : Fin C.m → Fin projectiveDivisorCover.m)
    (hidx : ∀ k, C.open_ k ≤ W.ι ⁻¹ᵁ projectiveDivisorCover.open_ (idx k)) :
    SmoothDivisorHom projectiveHypersurfaceDivisorData (openDivisorData W C idx hidx)
      (fM := W.ι)
      (fU := W.ι.resLE projectiveHypersurfaceComplement
        (W.ι ⁻¹ᵁ projectiveHypersurfaceComplement) le_rfl)
      (fZ := (ambientToProjective ⁻¹ᵁ W).ι)
      rfl (globalComplement_structure W) rfl where
  hsqU := Scheme.Hom.resLE_comp_ι _ _
  hsqZ := globalHypersurface_square W
  ρ := idx
  hρM := hidx
  hρU k := by
    change (W.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι ⁻¹ᵁ C.open_ k ≤
      W.ι.resLE projectiveHypersurfaceComplement
        (W.ι ⁻¹ᵁ projectiveHypersurfaceComplement) le_rfl ⁻¹ᵁ
        projectiveHypersurfaceComplement.ι ⁻¹ᵁ projectiveDivisorCover.open_ (idx k)
    rw [← Scheme.Hom.comp_preimage, Scheme.Hom.resLE_comp_ι, Scheme.Hom.comp_preimage]
    exact Scheme.Hom.preimage_mono _ (hidx k)
  hρZ k := by
    change openHypersurfaceMap W ⁻¹ᵁ C.open_ k ≤
      (ambientToProjective ⁻¹ᵁ W).ι ⁻¹ᵁ
        ambientToProjective ⁻¹ᵁ projectiveDivisorCover.open_ (idx k)
    rw [← Scheme.Hom.comp_preimage, globalHypersurface_square W, Scheme.Hom.comp_preimage]
    exact Scheme.Hom.preimage_mono _ (hidx k)
  hUnit {q} α := by
    refine ⟨1, ?_⟩
    simp only [Units.val_one, one_mul]
    change secPullback rfl _
      (secRes sAmbientP5L (opensInter_le projectiveDivisorCover.open_ (idx ∘ α) 0)
        (projectiveDivisorEquation (idx (α 0)))) =
      secRes (W.ι ≫ sAmbientP5L) (opensInter_le C.open_ α 0)
        (secPullback rfl (hidx (α 0)) (projectiveDivisorEquation (idx (α 0))))
    exact (congrArg (fun f => f (projectiveDivisorEquation (idx (α 0))))
      (secRes_comp_secPullback (rfl : W.ι ≫ sAmbientP5L = _)
        (opensInter_le projectiveDivisorCover.open_ (idx ∘ α) 0)
        (opensInter_le C.open_ α 0) _ (hidx (α 0)))).symm

theorem preimage_le_curve {V : ambientP5L.Opens} (h : V ≤ projectiveCurveComplement) :
    ambientToProjective ⁻¹ᵁ V ≤ U_C :=
  (ambientToProjective.preimage_mono h).trans ambientToProjective_preimage_curveComplement.le

theorem restrictedHypersurface_structure {V : ambientP5L.Opens}
    (h : V ≤ projectiveCurveComplement) :
    ambientXL.homOfLE (preimage_le_curve h) ≫ (U_C.ι ≫ sAmbientXL) =
      (ambientToProjective ⁻¹ᵁ V).ι ≫ sAmbientXL := by
  rw [← Category.assoc, Scheme.homOfLE_ι]

theorem restrictedComplement_square {V : ambientP5L.Opens}
    (h : V ≤ projectiveCurveComplement) :
    V.ι.resLE projectiveHypersurfaceComplement
        (V.ι ⁻¹ᵁ projectiveHypersurfaceComplement) le_rfl ≫
        projectiveComplementInCurveComplement =
      (V.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι ≫ ambientP5L.homOfLE h := by
  apply (cancel_mono projectiveCurveComplement.ι).mp
  calc (V.ι.resLE projectiveHypersurfaceComplement
          (V.ι ⁻¹ᵁ projectiveHypersurfaceComplement) le_rfl ≫
          projectiveComplementInCurveComplement) ≫ projectiveCurveComplement.ι
      = V.ι.resLE projectiveHypersurfaceComplement
          (V.ι ⁻¹ᵁ projectiveHypersurfaceComplement) le_rfl ≫
          projectiveHypersurfaceComplement.ι := by
        rw [Category.assoc, projectiveComplementInCurveComplement_square]
    _ = (V.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι ≫ V.ι := Scheme.Hom.resLE_comp_ι _ _
    _ = ((V.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι ≫ ambientP5L.homOfLE h) ≫
          projectiveCurveComplement.ι := by
        rw [Category.assoc, Scheme.homOfLE_ι]

theorem restrictedHypersurface_square {V : ambientP5L.Opens}
    (h : V ≤ projectiveCurveComplement) :
    ambientXL.homOfLE (preimage_le_curve h) ≫ ambientCurveComplementMap =
      openHypersurfaceMap V ≫ ambientP5L.homOfLE h := by
  apply (cancel_mono projectiveCurveComplement.ι).mp
  calc (ambientXL.homOfLE (preimage_le_curve h) ≫ ambientCurveComplementMap) ≫
          projectiveCurveComplement.ι
      = ambientXL.homOfLE (preimage_le_curve h) ≫ (U_C.ι ≫ ambientToProjective) := by
        rw [Category.assoc, ambientCurveComplementMap_square]
    _ = (ambientToProjective ⁻¹ᵁ V).ι ≫ ambientToProjective := by
        rw [← Category.assoc, Scheme.homOfLE_ι]
    _ = openHypersurfaceMap V ≫ V.ι := globalHypersurface_square V
    _ = (openHypersurfaceMap V ≫ ambientP5L.homOfLE h) ≫ projectiveCurveComplement.ι := by
        rw [Category.assoc, Scheme.homOfLE_ι]

theorem restricted_le {V : ambientP5L.Opens} (h : V ≤ projectiveCurveComplement)
    (CV : FinAffineCover V.toScheme) (r : Fin CV.m → Fin projectiveRestrictedCover.m)
    (hr : ∀ k, CV.open_ k ≤ ambientP5L.homOfLE h ⁻¹ᵁ projectiveRestrictedCover.open_ (r k))
    (k : Fin CV.m) :
    CV.open_ k ≤ V.ι ⁻¹ᵁ projectiveDivisorCover.open_ (projectiveRestrictedIndex (r k)) := by
  have h₁ := (hr k).trans
    ((ambientP5L.homOfLE h).preimage_mono (projectiveRestrictedCover_le (r k)))
  rw [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι] at h₁
  exact h₁

theorem restrictedEquation_pull {V : ambientP5L.Opens} (h : V ≤ projectiveCurveComplement)
    (CV : FinAffineCover V.toScheme) (r : Fin CV.m → Fin projectiveRestrictedCover.m)
    (hr : ∀ k, CV.open_ k ≤ ambientP5L.homOfLE h ⁻¹ᵁ projectiveRestrictedCover.open_ (r k))
    (k : Fin CV.m) :
    secPullback (openAmbient_structure h) (hr k) (projectiveRestrictedEquation (r k)) =
      openDivisorEquation V CV (projectiveRestrictedIndex ∘ r) (restricted_le h CV r hr) k := by
  suffices hs : (secPullback (openAmbient_structure h) (hr k)).comp
      (secPullback (sX := projectiveCurveComplement.ι ≫ sAmbientP5L) (sY := sAmbientP5L)
        rfl (projectiveRestrictedCover_le (r k))) =
      secPullback (sX := V.ι ≫ sAmbientP5L) (sY := sAmbientP5L)
        rfl (restricted_le h CV r hr k) by
    exact AlgHom.congr_fun hs _
  ext z
  change (projectiveCurveComplement.ι.appLE _ _ (projectiveRestrictedCover_le (r k)) ≫
    (ambientP5L.homOfLE h).appLE _ _ (hr k)).hom z =
      (V.ι.appLE _ _ (restricted_le h CV r hr k)).hom z
  rw [Scheme.Hom.appLE_comp_appLE]
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (appLE_congr (Scheme.homOfLE_ι ambientP5L h)
      (projectiveDivisorCover.open_ (projectiveRestrictedIndex (r k))) (CV.open_ k)
      (fun x hx => projectiveRestrictedCover_le (r k) (hr k hx))
      (restricted_le h CV r hr k))) z

/-- Restriction of the curve-complement divisor data to a smaller open model. -/
def restrictedHom {V : ambientP5L.Opens} (h : V ≤ projectiveCurveComplement)
    (CV : FinAffineCover V.toScheme) (iV : Fin CV.m → Fin projectiveDivisorCover.m)
    (hiV : ∀ k, CV.open_ k ≤ V.ι ⁻¹ᵁ projectiveDivisorCover.open_ (iV k))
    (r : Fin CV.m → Fin projectiveRestrictedCover.m)
    (hr : ∀ k, CV.open_ k ≤ ambientP5L.homOfLE h ⁻¹ᵁ projectiveRestrictedCover.open_ (r k)) :
    SmoothDivisorHom projectiveRestrictedDivisorData (openDivisorData V CV iV hiV)
      (fM := ambientP5L.homOfLE h)
      (fU := V.ι.resLE projectiveHypersurfaceComplement
        (V.ι ⁻¹ᵁ projectiveHypersurfaceComplement) le_rfl)
      (fZ := ambientXL.homOfLE (preimage_le_curve h))
      (openAmbient_structure h) (globalComplement_structure V)
      (restrictedHypersurface_structure h) where
  hsqU := restrictedComplement_square h
  hsqZ := restrictedHypersurface_square h
  ρ := r
  hρM := hr
  hρU k := by
    change (V.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι ⁻¹ᵁ CV.open_ k ≤
      V.ι.resLE projectiveHypersurfaceComplement
        (V.ι ⁻¹ᵁ projectiveHypersurfaceComplement) le_rfl ⁻¹ᵁ
        projectiveComplementInCurveComplement ⁻¹ᵁ projectiveRestrictedCover.open_ (r k)
    rw [← Scheme.Hom.comp_preimage, restrictedComplement_square h, Scheme.Hom.comp_preimage]
    exact Scheme.Hom.preimage_mono _ (hr k)
  hρZ k := by
    change openHypersurfaceMap V ⁻¹ᵁ CV.open_ k ≤
      ambientXL.homOfLE (preimage_le_curve h) ⁻¹ᵁ
        ambientCurveComplementMap ⁻¹ᵁ projectiveRestrictedCover.open_ (r k)
    rw [← Scheme.Hom.comp_preimage, restrictedHypersurface_square h, Scheme.Hom.comp_preimage]
    exact Scheme.Hom.preimage_mono _ (hr k)
  hUnit {q} α := by
    obtain ⟨u, hu⟩ := equation_unit V CV (projectiveRestrictedIndex ∘ r) iV
      (restricted_le h CV r hr) hiV α
    refine ⟨u, ?_⟩
    refine Eq.trans ?_ hu
    change secPullback (openAmbient_structure h) _
      (secRes (projectiveCurveComplement.ι ≫ sAmbientP5L)
        (opensInter_le projectiveRestrictedCover.open_ (r ∘ α) 0)
        (projectiveRestrictedEquation (r (α 0)))) =
      secRes (V.ι ≫ sAmbientP5L) (opensInter_le CV.open_ α 0)
        (openDivisorEquation V CV (projectiveRestrictedIndex ∘ r)
          (restricted_le h CV r hr) (α 0))
    rw [← restrictedEquation_pull h CV r hr (α 0)]
    exact (congrArg (fun f => f (projectiveRestrictedEquation (r (α 0))))
      (secRes_comp_secPullback (openAmbient_structure h)
        (opensInter_le projectiveRestrictedCover.open_ (r ∘ α) 0)
        (opensInter_le CV.open_ α 0) _ (hr (α 0)))).symm

end Homs

section Models

attribute [local semireducible] projectiveDivisorRestrictionHom
attribute [local semireducible] projectiveHypersurfaceDivisorData projectiveRestrictedDivisorData
attribute [local implicit_reducible] divisorMVCover divisorMVComplementCover
attribute [local implicit_reducible] FinAffineCover.interOpens FinAffineCover.ofOpensFamily
attribute [local implicit_reducible] model complementModel
attribute [local irreducible] pullbackChainMap

/-- The core model of an open divisor model. -/
def cm (D : OpenDivisorModel) : Core.Model GenericField where
  M := D.W.toScheme
  U := (D.W.ι ⁻¹ᵁ projectiveHypersurfaceComplement).toScheme
  Z := (ambientToProjective ⁻¹ᵁ D.W).toScheme
  sM := D.W.ι ≫ sAmbientP5L
  sU := (D.W.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι ≫ D.W.ι ≫ sAmbientP5L
  sZ := (ambientToProjective ⁻¹ᵁ D.W).ι ≫ sAmbientXL
  j := (D.W.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι
  i := openHypersurfaceMap D.W
  hj := rfl
  hi := openHypersurfaceMap_structure D.W
  data := D.data

/-- Restriction between open models along any refinement of covers. -/
def openCoreHom {D E : OpenDivisorModel} (h : E.W ≤ D.W)
    (r : Fin E.cover.m → Fin D.cover.m)
    (hr : ∀ k, E.cover.open_ k ≤ ambientP5L.homOfLE h ⁻¹ᵁ D.cover.open_ (r k)) :
    Core.Hom (cm D) (cm E) where
  fM := ambientP5L.homOfLE h
  fU := openComplementMap h
  fZ := ambientXL.homOfLE (ambientToProjective.preimage_mono h)
  hfM := openAmbient_structure h
  hfU := openComplement_structure h
  hfZ := openHypersurface_structure h
  hom := openHomU h D.cover E.cover D.index E.index D.cover_le E.cover_le r hr

/-- The global hypersurface model. -/
def globalModel : Core.Model GenericField where
  M := ambientP5L
  U := projectiveHypersurfaceComplement.toScheme
  Z := ambientXL
  sM := sAmbientP5L
  sU := projectiveHypersurfaceComplement.ι ≫ sAmbientP5L
  sZ := sAmbientXL
  j := projectiveHypersurfaceComplement.ι
  i := ambientToProjective
  hj := rfl
  hi := ambientToProjective_comp_structure
  data := projectiveHypersurfaceDivisorData

/-- The hypersurface model on the complement of the incidence curve. -/
def restrictedModel : Core.Model GenericField where
  M := projectiveCurveComplement.toScheme
  U := projectiveHypersurfaceComplement.toScheme
  Z := U_C.toScheme
  sM := projectiveCurveComplement.ι ≫ sAmbientP5L
  sU := projectiveHypersurfaceComplement.ι ≫ sAmbientP5L
  sZ := U_C.ι ≫ sAmbientXL
  j := projectiveComplementInCurveComplement
  i := ambientCurveComplementMap
  hj := projectiveComplementInCurveComplement_comp_structure
  hi := ambientCurveComplementMap_comp_structure
  data := projectiveRestrictedDivisorData

/-- The global restriction defining the supported Gysin map. -/
def globalRestriction : Core.Hom globalModel restrictedModel where
  fM := projectiveCurveComplement.ι
  fU := 𝟙 _
  fZ := U_C.ι
  hfM := rfl
  hfU := Category.id_comp _
  hfZ := rfl
  hom := projectiveDivisorRestrictionHom

/-- Restriction of the global model to an open model. -/
def globalCoreHom (D : OpenDivisorModel) : Core.Hom globalModel (cm D) where
  fM := D.W.ι
  fU := D.W.ι.resLE projectiveHypersurfaceComplement
    (D.W.ι ⁻¹ᵁ projectiveHypersurfaceComplement) le_rfl
  fZ := (ambientToProjective ⁻¹ᵁ D.W).ι
  hfM := rfl
  hfU := globalComplement_structure D.W
  hfZ := rfl
  hom := globalHom D.W D.cover D.index D.cover_le

/-- Restriction of the curve-complement model to a smaller open model. -/
def restrictedCoreHom (D : OpenDivisorModel) (h : D.W ≤ projectiveCurveComplement)
    (r : Fin D.cover.m → Fin projectiveRestrictedCover.m)
    (hr : ∀ k, D.cover.open_ k ≤
      ambientP5L.homOfLE h ⁻¹ᵁ projectiveRestrictedCover.open_ (r k)) :
    Core.Hom restrictedModel (cm D) where
  fM := ambientP5L.homOfLE h
  fU := D.W.ι.resLE projectiveHypersurfaceComplement
    (D.W.ι ⁻¹ᵁ projectiveHypersurfaceComplement) le_rfl
  fZ := ambientXL.homOfLE (preimage_le_curve h)
  hfM := openAmbient_structure h
  hfU := globalComplement_structure D.W
  hfZ := restrictedHypersurface_structure h
  hom := restrictedHom h D.cover D.index D.cover_le r hr

theorem homOfLE_comm {X : Scheme.{0}} {T V V' W : X.Opens}
    (h₁ : T ≤ V) (h₂ : V ≤ W) (h₃ : T ≤ V') (h₄ : V' ≤ W) :
    X.homOfLE h₁ ≫ X.homOfLE h₂ = X.homOfLE h₃ ≫ X.homOfLE h₄ :=
  (X.homOfLE_homOfLE h₁ h₂).trans (X.homOfLE_homOfLE h₃ h₄).symm

theorem homOfLE_ι_comm {X : Scheme.{0}} {T V V' : X.Opens} (h₁ : T ≤ V) (h₂ : T ≤ V') :
    X.homOfLE h₁ ≫ V.ι = X.homOfLE h₂ ≫ V'.ι :=
  (X.homOfLE_ι h₁).trans (X.homOfLE_ι h₂).symm

theorem complement_comm {V W : ambientP5L.Opens} (h : V ≤ W) :
    openComplementMap h ≫ W.ι.resLE projectiveHypersurfaceComplement
        (W.ι ⁻¹ᵁ projectiveHypersurfaceComplement) le_rfl =
      V.ι.resLE projectiveHypersurfaceComplement
        (V.ι ⁻¹ᵁ projectiveHypersurfaceComplement) le_rfl := by
  apply (cancel_mono projectiveHypersurfaceComplement.ι).mp
  calc (openComplementMap h ≫ W.ι.resLE projectiveHypersurfaceComplement
          (W.ι ⁻¹ᵁ projectiveHypersurfaceComplement) le_rfl) ≫
          projectiveHypersurfaceComplement.ι
      = openComplementMap h ≫ ((W.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι ≫ W.ι) :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Scheme.Hom.resLE_comp_ι _ _))
    _ = ((V.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι ≫ ambientP5L.homOfLE h) ≫ W.ι :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ W.ι) (openComplementMap_square h))
    _ = (V.ι ⁻¹ᵁ projectiveHypersurfaceComplement).ι ≫ V.ι :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Scheme.homOfLE_ι _ _))
    _ = V.ι.resLE projectiveHypersurfaceComplement
          (V.ι ⁻¹ᵁ projectiveHypersurfaceComplement) le_rfl ≫
          projectiveHypersurfaceComplement.ι := (Scheme.Hom.resLE_comp_ι _ _).symm

/-- The union cover refined by itself, retaining the second factor's equation. -/
def refinedModel : OpenDivisorModel where
  W := divisorMVOpen 0
  cover := (divisorMVCover 0).interCover (divisorMVCover 0)
  index := fun k => divisorMVCoverIndex 0
    ((divisorMVCover 0).interCoverRight (divisorMVCover 0) k)
  cover_le := fun k => ((divisorMVCover 0).interCoverRight_le (divisorMVCover 0) k).trans
    (divisorMVCover_le_ambient 0 _)

/-- A complement chart maps to its union chart and to the chart of its restricted index. -/
def refIndex (i : Fin ((2 * projectiveDivisorCover.m) * projectiveRestrictedCover.m)) :
    Fin ((2 * projectiveDivisorCover.m) * (2 * projectiveDivisorCover.m)) :=
  finProdFinEquiv ((finProdFinEquiv.symm i).1,
    finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm i).1).1,
      projectiveRestrictedIndex (finProdFinEquiv.symm i).2))

theorem refIndex_fst (i : Fin ((2 * projectiveDivisorCover.m) * projectiveRestrictedCover.m)) :
    (finProdFinEquiv.symm (refIndex i)).1 = (finProdFinEquiv.symm i).1 := by
  unfold refIndex
  rw [Equiv.symm_apply_apply]

theorem refIndex_snd (i : Fin ((2 * projectiveDivisorCover.m) * projectiveRestrictedCover.m)) :
    (finProdFinEquiv.symm (finProdFinEquiv.symm (refIndex i)).2).2 =
      projectiveRestrictedIndex (finProdFinEquiv.symm i).2 := by
  unfold refIndex
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem chart_mk_le (b : Fin 2) (c : Fin projectiveDivisorCover.m) :
    projectionAmbientOpen b ⊓ projectiveDivisorCover.open_ c ≤
      divisorMVChart (finProdFinEquiv (b, c)) := by
  change _ ≤ projectionAmbientOpen (finProdFinEquiv.symm (finProdFinEquiv (b, c))).1 ⊓
    projectiveDivisorCover.open_ (finProdFinEquiv.symm (finProdFinEquiv (b, c))).2
  rw [Equiv.symm_apply_apply]

theorem interCover_mk_le {X : Scheme.{0}} [X.IsSeparated] (U V : FinAffineCover X)
    (a : Fin U.m) (b : Fin V.m) :
    U.open_ a ⊓ V.open_ b ≤ (U.interCover V).open_ (finProdFinEquiv (a, b)) := by
  change _ ≤ U.open_ (finProdFinEquiv.symm (finProdFinEquiv (a, b))).1 ⊓
    V.open_ (finProdFinEquiv.symm (finProdFinEquiv (a, b))).2
  rw [Equiv.symm_apply_apply]

theorem complementChart_le (i : Fin (divisorMVComplementCover 0).m) :
    (divisorMVComplementCover 0).open_ i ≤
      (divisorMVOpen 0 ⊓ projectiveCurveComplement).ι ⁻¹ᵁ
        (divisorMVOpen 0 ⊓ divisorMVChart (finProdFinEquiv.symm i).1) := by
  intro x hx
  have h := hx.1
  rw [divisorMVCover_toAmbient] at h
  exact h

theorem restrictedIndex_le (i : Fin (divisorMVComplementCover 0).m) :
    (divisorMVComplementCover 0).open_ i ≤
      ambientP5L.homOfLE (inf_le_right :
        divisorMVOpen 0 ⊓ projectiveCurveComplement ≤ projectiveCurveComplement) ⁻¹ᵁ
        projectiveRestrictedCover.open_ (finProdFinEquiv.symm i).2 := by
  have h₁ : (divisorMVComplementCover 0).open_ i ≤
      (divisorMVOpen 0 ⊓ projectiveCurveComplement).ι ⁻¹ᵁ
        (projectiveCurveComplement.ι ''ᵁ
          projectiveRestrictedCover.open_ (finProdFinEquiv.symm i).2) :=
    fun x hx => hx.2
  rw [← Scheme.homOfLE_ι ambientP5L (inf_le_right :
    divisorMVOpen 0 ⊓ projectiveCurveComplement ≤ projectiveCurveComplement),
    Scheme.Hom.comp_preimage, Scheme.Hom.preimage_image_eq] at h₁
  exact h₁

theorem refIndex_le (i : Fin (divisorMVComplementCover 0).m) :
    (divisorMVComplementCover 0).open_ i ≤
      ambientP5L.homOfLE (inf_le_left :
        divisorMVOpen 0 ⊓ projectiveCurveComplement ≤ divisorMVOpen 0) ⁻¹ᵁ
        ((divisorMVCover 0).interCover (divisorMVCover 0)).open_ (refIndex i) := by
  refine le_trans ?_ ((ambientP5L.homOfLE _).preimage_mono
    (interCover_mk_le (divisorMVCover 0) (divisorMVCover 0) _ _))
  rw [Scheme.Hom.preimage_inf]
  refine le_inf (divisorMVComplementCover_le 0 i) ?_
  change _ ≤ ambientP5L.homOfLE inf_le_left ⁻¹ᵁ (divisorMVOpen 0).ι ⁻¹ᵁ
    (divisorMVOpen 0 ⊓ divisorMVChart (finProdFinEquiv (_, _)))
  rw [← Scheme.Hom.comp_preimage, Scheme.homOfLE_ι]
  refine le_trans ?_ ((divisorMVOpen 0 ⊓ projectiveCurveComplement).ι.preimage_mono
    (inf_le_inf_left _ (chart_mk_le _ _)))
  intro x hx
  have h₁ := complementChart_le i hx
  have h₂ := restricted_le inf_le_right (divisorMVComplementCover 0)
    (fun i => (finProdFinEquiv.symm i).2) restrictedIndex_le i hx
  exact ⟨h₁.1, h₁.2.1, h₂⟩

/-- The refined restriction to the curve complement. -/
def refinedHom : Core.Hom (cm refinedModel) (cm (complementModel 0)) :=
  openCoreHom (D := refinedModel) (E := complementModel 0) inf_le_left refIndex refIndex_le

/-- The restriction of the curve-complement model to the union complement vertex. -/
def restrictedVertexHom : Core.Hom restrictedModel (cm (complementModel 0)) :=
  restrictedCoreHom (complementModel 0) inf_le_right
    (fun i => (finProdFinEquiv.symm i).2) restrictedIndex_le

theorem globalSquare_M :
    refinedHom.fM ≫ (globalCoreHom refinedModel).fM =
      restrictedVertexHom.fM ≫ globalRestriction.fM :=
  homOfLE_ι_comm (X := ambientP5L) (T := divisorMVOpen 0 ⊓ projectiveCurveComplement)
    (V := divisorMVOpen 0) (V' := projectiveCurveComplement) inf_le_left inf_le_right

theorem globalSquare_U :
    refinedHom.fU ≫ (globalCoreHom refinedModel).fU =
      restrictedVertexHom.fU ≫ globalRestriction.fU :=
  (complement_comm inf_le_left).trans (Category.comp_id _).symm

theorem globalSquare_Z :
    refinedHom.fZ ≫ (globalCoreHom refinedModel).fZ =
      restrictedVertexHom.fZ ≫ globalRestriction.fZ :=
  homOfLE_ι_comm (X := ambientXL)
    (T := ambientToProjective ⁻¹ᵁ (divisorMVOpen 0 ⊓ projectiveCurveComplement))
    (V := ambientToProjective ⁻¹ᵁ divisorMVOpen 0) (V' := U_C)
    (ambientToProjective.preimage_mono inf_le_left) (preimage_le_curve inf_le_right)

theorem globalSquare_idx :
    (globalCoreHom refinedModel).hom.ρ ∘ refinedHom.hom.ρ =
      globalRestriction.hom.ρ ∘ restrictedVertexHom.hom.ρ :=
  funext fun i => refIndex_snd i

theorem refinedLeft_le (k : Fin refinedModel.cover.m) :
    refinedModel.cover.open_ k ≤
      ambientP5L.homOfLE (le_refl (divisorMVOpen 0)) ⁻¹ᵁ
        (divisorMVCover 0).open_ ((divisorMVCover 0).interCoverLeft (divisorMVCover 0) k) := by
  rw [Scheme.homOfLE_rfl]
  exact (divisorMVCover 0).interCoverLeft_le (divisorMVCover 0) k

theorem complementId_le (k : Fin (divisorMVComplementCover 0).m) :
    (divisorMVComplementCover 0).open_ k ≤
      ambientP5L.homOfLE (le_refl (divisorMVOpen 0 ⊓ projectiveCurveComplement)) ⁻¹ᵁ
        (divisorMVComplementCover 0).open_ k := by
  rw [Scheme.homOfLE_rfl]
  exact le_rfl

/-- Refinement of the union vertex along the first factor. -/
def refinedLeftHom : Core.Hom fixedCube.whole.A (cm refinedModel) :=
  openCoreHom (D := model 0) (E := refinedModel) (le_refl (divisorMVOpen 0))
    ((divisorMVCover 0).interCoverLeft (divisorMVCover 0)) refinedLeft_le

/-- The identity restriction of the complement vertex. -/
def complementIdHom : Core.Hom fixedCube.off.A (cm (complementModel 0)) :=
  openCoreHom (D := complementModel 0) (E := complementModel 0)
    (le_refl (divisorMVOpen 0 ⊓ projectiveCurveComplement)) id complementId_le

theorem refineSquare_M :
    refinedHom.fM ≫ refinedLeftHom.fM = complementIdHom.fM ≫ fixedCube.a.fM :=
  homOfLE_comm (X := ambientP5L)
    (T := divisorMVOpen 0 ⊓ projectiveCurveComplement) (V := divisorMVOpen 0)
    (V' := divisorMVOpen 0 ⊓ projectiveCurveComplement) (W := divisorMVOpen 0)
    inf_le_left le_rfl le_rfl inf_le_left

theorem refineSquare_U :
    refinedHom.fU ≫ refinedLeftHom.fU = complementIdHom.fU ≫ fixedCube.a.fU :=
  (openComplementMap_comp (T := divisorMVOpen 0 ⊓ projectiveCurveComplement)
      (V := divisorMVOpen 0) (W := divisorMVOpen 0) inf_le_left le_rfl).trans
    (openComplementMap_comp (T := divisorMVOpen 0 ⊓ projectiveCurveComplement)
      (V := divisorMVOpen 0 ⊓ projectiveCurveComplement) (W := divisorMVOpen 0)
      le_rfl inf_le_left).symm

theorem refineSquare_Z :
    refinedHom.fZ ≫ refinedLeftHom.fZ = complementIdHom.fZ ≫ fixedCube.a.fZ :=
  homOfLE_comm (X := ambientXL)
    (T := ambientToProjective ⁻¹ᵁ (divisorMVOpen 0 ⊓ projectiveCurveComplement))
    (V := ambientToProjective ⁻¹ᵁ divisorMVOpen 0)
    (V' := ambientToProjective ⁻¹ᵁ (divisorMVOpen 0 ⊓ projectiveCurveComplement))
    (W := ambientToProjective ⁻¹ᵁ divisorMVOpen 0)
    (ambientToProjective.preimage_mono inf_le_left) le_rfl le_rfl
    (ambientToProjective.preimage_mono inf_le_left)

theorem refineSquare_idx :
    refinedLeftHom.hom.ρ ∘ refinedHom.hom.ρ = fixedCube.a.hom.ρ ∘ complementIdHom.hom.ρ :=
  funext fun i => refIndex_fst i

/-- A presentation morphism over identity maps induces the identity. -/
theorem can_id {K : Type} [CommRing K] {p : Pair K} {P Q : Pres p} {a : p.Hom p}
    (m : P.Mor Q a) (hg : a.g = 𝟙 _) (hgV : a.gV = 𝟙 _)
    (hY : Nonempty (FinAffineCover p.Y)) (hV : Nonempty (FinAffineCover p.V)) (n : ℤ)
    (z : H_dR_support p.hj hY hV n) : m.can hY hV hY hV n z = z :=
  (m.can_eq_of_eq (Pres.Mor.id P) hg hgV hY hV hY hV n z).trans
    ((Pres.Mor.id P).refinement_can hY hV n z)

/-- The fixed union Gysin map may be computed on the refined cover. -/
theorem gysin_refined
    (hM : Nonempty (FinAffineCover (divisorMVOpen 0).toScheme))
    (hM' : Nonempty (FinAffineCover (divisorMVOpen 0 ⊓ projectiveCurveComplement).toScheme))
    (hZ : Nonempty (FinAffineCover (ambientToProjective ⁻¹ᵁ divisorMVOpen 0).toScheme))
    (hZ' : Nonempty (FinAffineCover
      (ambientToProjective ⁻¹ᵁ (divisorMVOpen 0 ⊓ projectiveCurveComplement)).toScheme))
    (y : H_dR_support fixedCube.a.hfZ hZ hZ' 10) :
    supportedDivisorGysin fixedCube.a.hom hM hM' hZ hZ' y =
      supportedDivisorGysin refinedHom.hom hM hM' hZ hZ' y := by
  exact (can_id (p := pairM fixedCube.a)
      (morM refinedLeftHom fixedCube.a refinedHom complementIdHom refineSquare_M
        refineSquare_idx)
      (Scheme.homOfLE_rfl _ _) (Scheme.homOfLE_rfl _ _) hM hM' 12
      (supportedDivisorGysin fixedCube.a.hom hM hM' hZ hZ' y)).symm.trans
    ((gysin_can refinedLeftHom fixedCube.a refinedHom complementIdHom refineSquare_M
        refineSquare_U refineSquare_Z refineSquare_idx hM hM' hZ hZ' hM hM' hZ hZ' y).trans
      (congrArg (fun w => supportedDivisorGysin refinedHom.hom hM hM' hZ hZ' w)
        (can_id (p := pairZ fixedCube.a)
          (morZ refinedLeftHom fixedCube.a refinedHom complementIdHom refineSquare_Z
            refineSquare_idx)
          (Scheme.homOfLE_rfl _ _) (Scheme.homOfLE_rfl _ _) hZ hZ' 10 y)))

end Models

section Final

open QcrGysinBTDivisorRoof

/-- The global supported Gysin map is the Gysin map of the global restriction of models. -/
theorem gysinX_eq : gysinX_L_support = supportedDivisorGysin globalRestriction.hom hAmbientP5L
    (hProjectiveOpen projectiveCurveComplement) hAmbient hUC := rfl

/-- The excision square with arbitrary witnesses of the affine covers. -/
theorem gysin_excision_square_aux
    {P : Pres (openPair sAmbientXL U_C)} {Q : Pres (pairZ fixedCube.a)}
    {a : (openPair sAmbientXL U_C).Hom (pairZ fixedCube.a)} (m : P.Mor Q a)
    (hg : a.g = (ambientToProjective ⁻¹ᵁ divisorMVOpen 0).ι)
    (hgV : a.gV ≫ U_C.ι =
      (ambientToProjective ⁻¹ᵁ (divisorMVOpen 0 ⊓ projectiveCurveComplement)).ι)
    (hM : Nonempty (FinAffineCover fixedCube.whole.A.M))
    (hM' : Nonempty (FinAffineCover fixedCube.off.A.M))
    (hZ : Nonempty (FinAffineCover fixedCube.whole.A.Z))
    (hZ' : Nonempty (FinAffineCover fixedCube.off.A.Z))
    (hY : Nonempty (FinAffineCover (pairZ fixedCube.a).Y))
    (hV : Nonempty (FinAffineCover (pairZ fixedCube.a).V))
    (z : CurveGlobalSupport) :
    curveSupportExcision 12 (gysinX_L_support z) =
      supportedDivisorGysin fixedCube.a.hom hM hM' hZ hZ' (m.can hAmbient hUC hY hV 10 z) := by
  have h₁ : curveSupportExcision 12 (gysinX_L_support z) =
      (morM (globalCoreHom refinedModel) globalRestriction refinedHom restrictedVertexHom
        globalSquare_M globalSquare_idx).can hAmbientP5L
        (hProjectiveOpen projectiveCurveComplement) hM hM' 12 (gysinX_L_support z) :=
    curveSupportExcision_can 12 (gysinX_L_support z)
      (morM (globalCoreHom refinedModel) globalRestriction refinedHom restrictedVertexHom
        globalSquare_M globalSquare_idx) rfl
      (Scheme.homOfLE_ι ambientP5L (inf_le_right :
        divisorMVOpen 0 ⊓ projectiveCurveComplement ≤ projectiveCurveComplement))
  have h₀ : (morM (globalCoreHom refinedModel) globalRestriction refinedHom restrictedVertexHom
      globalSquare_M globalSquare_idx).can hAmbientP5L
      (hProjectiveOpen projectiveCurveComplement) hM hM' 12 (gysinX_L_support z) =
      (morM (globalCoreHom refinedModel) globalRestriction refinedHom restrictedVertexHom
      globalSquare_M globalSquare_idx).can hAmbientP5L
      (hProjectiveOpen projectiveCurveComplement) hM hM' 12
      (supportedDivisorGysin globalRestriction.hom hAmbientP5L
        (hProjectiveOpen projectiveCurveComplement) hAmbient hUC z) :=
    congrArg (fun w => (morM (globalCoreHom refinedModel) globalRestriction refinedHom restrictedVertexHom
      globalSquare_M globalSquare_idx).can hAmbientP5L
      (hProjectiveOpen projectiveCurveComplement) hM hM' 12 w)
      (LinearMap.congr_fun gysinX_eq z)
  have h₂ := gysin_can (globalCoreHom refinedModel) globalRestriction refinedHom restrictedVertexHom
    globalSquare_M globalSquare_U globalSquare_Z globalSquare_idx
    hAmbientP5L (hProjectiveOpen projectiveCurveComplement) hAmbient hUC hM hM' hZ hZ' z
  have h₃ : (morZ (globalCoreHom refinedModel) globalRestriction refinedHom restrictedVertexHom
      globalSquare_Z globalSquare_idx).can hAmbient hUC hZ hZ' 10 z =
      m.can hAmbient hUC hY hV 10 z :=
    Pres.Mor.can_eq_of_eq (morZ (globalCoreHom refinedModel) globalRestriction refinedHom restrictedVertexHom
      globalSquare_Z globalSquare_idx) m hg.symm
      ((cancel_mono U_C.ι).mp ((Scheme.homOfLE_ι ambientXL
        (preimage_le_curve (inf_le_right :
          divisorMVOpen 0 ⊓ projectiveCurveComplement ≤ projectiveCurveComplement))).trans
        hgV.symm))
      hAmbient hUC hZ hZ' 10 z
  have h₄ := gysin_refined hM hM' hZ hZ' (m.can hAmbient hUC hY hV 10 z)
  exact (h₁.trans (h₀.trans h₂)).trans ((congrArg (fun w => supportedDivisorGysin refinedHom.hom
    hM hM' hZ hZ' w) h₃).trans h₄.symm)

/-- The Gysin excision square: curve-support excision of the global supported Gysin class
is the fixed union-vertex Gysin map of the canonically restricted class. -/
theorem gysin_excision_square
    {P : Pres (openPair sAmbientXL U_C)} {Q : Pres (pairZ fixedCube.a)}
    {a : (openPair sAmbientXL U_C).Hom (pairZ fixedCube.a)} (m : P.Mor Q a)
    (hg : a.g = (ambientToProjective ⁻¹ᵁ divisorMVOpen 0).ι)
    (hgV : a.gV ≫ U_C.ι =
      (ambientToProjective ⁻¹ᵁ (divisorMVOpen 0 ⊓ projectiveCurveComplement)).ι)
    (z : CurveGlobalSupport) :
    curveSupportExcision 12 (gysinX_L_support z) =
      supportedDivisorGysin fixedCube.a.hom
        ⟨fixedCube.whole.A.data.covM⟩ ⟨fixedCube.off.A.data.covM⟩
        ⟨fixedCube.whole.A.data.covZ⟩ ⟨fixedCube.off.A.data.covZ⟩
        (m.can hAmbient hUC ⟨fixedCube.whole.A.data.covZ⟩ ⟨fixedCube.off.A.data.covZ⟩ 10 z) :=
  gysin_excision_square_aux m hg hgV _ _ _ _ _ _ z

end Final

end GysinA

/-- The divisor endpoint of the roof after excision, enlargement and forgetting support. -/
def roofDivisorBoundary (x : CurveOverlapSupport hOff) :
    H_dR sAmbientP5L hAmbientP5L 12 :=
  forgetSupport_monicComplementEquiv
    (monicSupportEnlarge ((curveSupportExcision 12).symm
      (supportedDivisorGysin fixedCube.a.hom
        ⟨fixedCube.whole.A.data.covM⟩ ⟨fixedCube.off.A.data.covM⟩
        ⟨fixedCube.whole.A.data.covZ⟩ ⟨fixedCube.off.A.data.covZ⟩
        (divisorMVConnecting (curveOverlapToRoof x)))))

/-- Assembly step with the Gysin class abstracted: once the fixed union-vertex class is the
curve-support excision of the global supported Gysin class, the roof boundary is the ambient
divisor Gysin class. -/
theorem roofBoundary_of_excision (z : CurveGlobalSupport) (t)
    (h : t = curveSupportExcision 12 (gysinX_L_support z)) :
    forgetSupport_monicComplementEquiv
      (monicSupportEnlarge ((curveSupportExcision 12).symm t)) = ambientDivisorGysin z := by
  subst h
  rw [Equiv.symm_apply_apply, monicSupportEnlarge_eq]
  exact ambientDivisorGysin_eq_monic z

/-- **Divisor endpoint.** The roof divisor boundary of an overlap class is the ambient divisor
Gysin class of its concrete boundary lift, with sign `+1`. -/
theorem divisorMVConnecting_eq_concrete (x : CurveOverlapSupport hOff) :
    roofDivisorBoundary x = ambientDivisorGysin (concreteBoundaryLift x) := by
  obtain ⟨P, Q, a, m, ⟨hg, hgV⟩, e⟩ := MVB.divisor_mv_can x
  unfold roofDivisorBoundary
  rw [e]
  refine roofBoundary_of_excision _ _ ?_
  refine Eq.trans
    (DFunLike.congr_fun (?_ : _ = supportedDivisorGysin fixedCube.a.hom _ _ _ _) _)
    (GysinA.gysin_excision_square_aux m hg hgV _ _ _ _ _ _ (concreteBoundaryLift x)).symm
  rfl

end QcrGysinBTMVEndpointDivisor
