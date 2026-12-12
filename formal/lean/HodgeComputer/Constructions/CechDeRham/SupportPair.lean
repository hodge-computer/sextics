import HodgeComputer.Constructions.CechDeRham.Support

/-!
# Compatible covers for supported de Rham cohomology

A commutative square equipped with compatible refinements gives a map
of the mapping fibers. The maps compose on the complexes themselves.

Prepared for fqlx with OpenAI Codex assistance.
-/

set_option autoImplicit false
noncomputable section
namespace HodgeComputer.CechDeRham

open CategoryTheory AlgebraicGeometry
universe u

variable {X U Y V Z W : Scheme.{u}} {j : U ⟶ X} {i : V ⟶ Y} {l : W ⟶ Z}

/-- Two affine covers with a choice of ambient chart over each source chart. -/
structure PairCover (j : U ⟶ X) where
  x : FinAffineCover X
  u : FinAffineCover U
  idx : Fin u.m → Fin x.m
  sub : ∀ a, u.open_ a ≤ j ⁻¹ᵁ x.open_ (idx a)

namespace PairCover

/-- The two refinements agree on the chosen ambient indices. -/
structure Map (A : PairCover j) (B : PairCover i) (f : X ⟶ Y) (g : U ⟶ V) where
  ix : Fin A.x.m → Fin B.x.m
  iu : Fin A.u.m → Fin B.u.m
  subx : ∀ a, A.x.open_ a ≤ f ⁻¹ᵁ B.x.open_ (ix a)
  subu : ∀ a, A.u.open_ a ≤ g ⁻¹ᵁ B.u.open_ (iu a)
  comm : ix ∘ A.idx = B.idx ∘ iu

def id (A : PairCover j) : Map A A (𝟙 X) (𝟙 U) :=
  ⟨fun a => a, fun a => a, fun _ => le_rfl, fun _ => le_rfl, rfl⟩

variable {A : PairCover j} {B : PairCover i} {C : PairCover l}
  {f : X ⟶ Y} {g : U ⟶ V} {f' : Y ⟶ Z} {g' : V ⟶ W}

def Map.comp (r : Map A B f g) (t : Map B C f' g') : Map A C (f ≫ f') (g ≫ g') where
  ix := t.ix ∘ r.ix
  iu := t.iu ∘ r.iu
  subx a _ h := t.subx _ (r.subx a h)
  subu a _ h := t.subu _ (r.subu a h)
  comm := by rw [Function.comp_assoc, r.comm, ← Function.comp_assoc, t.comm, Function.comp_assoc]

variable {K : Type u} [CommRing K]
  {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sV : V ⟶ Spec (CommRingCat.of K)}
  {sZ : Z ⟶ Spec (CommRingCat.of K)} {sW : W ⟶ Spec (CommRingCat.of K)}
  (hj : j ≫ sX = sU) (hi : i ≫ sY = sV)
  (hf : f ≫ sY = sX) (hg : g ≫ sV = sU) (h : g ≫ i = j ≫ f)

abbrev complex (A : PairCover j) (hj : j ≫ sX = sU) :=
  supportComplex hj A.x A.u A.idx A.sub

private theorem pull_eq {f f' : U ⟶ Y} (e : f = f')
    (hf : f ≫ sY = sU) (hf' : f' ≫ sY = sU)
    (A : FinAffineCover U) (B : FinAffineCover Y) {a b : Fin A.m → Fin B.m}
    (h : a = b) (ha : ∀ n, A.open_ n ≤ f ⁻¹ᵁ B.open_ (a n))
    (hb : ∀ n, A.open_ n ≤ f' ⁻¹ᵁ B.open_ (b n)) :
    pullbackChainMap hf A B a ha = pullbackChainMap hf' A B b hb := by
  subst f' b
  rfl

namespace Map

variable (r : Map A B f g)

theorem square (r : Map A B f g) (hj : j ≫ sX = sU) (hi : i ≫ sY = sV)
    (hf : f ≫ sY = sX) (hg : g ≫ sV = sU) (h : g ≫ i = j ≫ f) :
    (pullbackChainMap hj A.u A.x A.idx A.sub).comp
        (pullbackChainMap hf A.x B.x r.ix r.subx) =
      (pullbackChainMap hg A.u B.u r.iu r.subu).comp
        (pullbackChainMap hi B.u B.x B.idx B.sub) := by
  rw [pullbackChainMap_comp, pullbackChainMap_comp]
  exact pull_eq h.symm _ _ _ _ r.comm _ _

def chain (r : Map A B f g) (hj : j ≫ sX = sU) (hi : i ≫ sY = sV)
    (hf : f ≫ sY = sX) (hg : g ≫ sV = sU) (h : g ≫ i = j ≫ f) :
    KChainMap (B.complex hi) (A.complex hj) :=
  KComplex.fibMap _ _ (r.square hj hi hf hg h)

theorem chain_congr {f₁ : X ⟶ Y} {g₁ : U ⟶ V} (r : Map A B f g) (t : Map A B f₁ g₁)
    (hj : j ≫ sX = sU) (hi : i ≫ sY = sV) (hf : f ≫ sY = sX) (hg : g ≫ sV = sU)
    (h : g ≫ i = j ≫ f) (hf₁ : f₁ ≫ sY = sX) (hg₁ : g₁ ≫ sV = sU)
    (h₁ : g₁ ≫ i = j ≫ f₁) (ef : f = f₁) (eg : g = g₁)
    (ex : r.ix = t.ix) (eu : r.iu = t.iu) :
    r.chain hj hi hf hg h = t.chain hj hi hf₁ hg₁ h₁ := by
  subst f₁ g₁
  cases r
  cases t
  simp only at ex eu
  subst_vars
  rfl

theorem chain_id (A : PairCover j) (hj : j ≫ sX = sU) :
    (PairCover.id A).chain hj hj (Category.id_comp _) (Category.id_comp _) (by simp) =
      KChainMap.id (A.complex hj) := by
  apply KChainMap.ext
  intro n
  refine LinearMap.ext fun z => Prod.ext ?_ ?_
  · exact DFunLike.congr_fun (congrArg (fun a => KChainMap.f a n)
      (refinementMap_id sX A.x)) z.1
  · exact DFunLike.congr_fun (congrArg (fun a => KChainMap.f a (n-1))
      (refinementMap_id sU A.u)) z.2

theorem chain_comp (r : Map A B f g) (t : Map B C f' g')
    (hj : j ≫ sX = sU) (hi : i ≫ sY = sV) (hl : l ≫ sZ = sW)
    (hf : f ≫ sY = sX) (hg : g ≫ sV = sU) (h : g ≫ i = j ≫ f)
    (hf' : f' ≫ sZ = sY) (hg' : g' ≫ sW = sV) (h' : g' ≫ l = i ≫ f') :
    (r.chain hj hi hf hg h).comp (t.chain hi hl hf' hg' h') =
      (r.comp t).chain hj hl (by rw [Category.assoc, hf', hf])
        (by rw [Category.assoc, hg', hg])
        (by rw [Category.assoc, h', ← Category.assoc, h, Category.assoc]) := by
  apply KChainMap.ext
  intro n
  refine LinearMap.ext fun z => Prod.ext ?_ ?_
  · exact DFunLike.congr_fun (congrArg (fun a => KChainMap.f a n)
      (pullbackChainMap_comp hf hf' A.x B.x C.x r.ix r.subx t.ix t.subx)) z.1
  · exact DFunLike.congr_fun (congrArg (fun a => KChainMap.f a (n-1))
      (pullbackChainMap_comp hg hg' A.u B.u C.u r.iu r.subu t.iu t.subu)) z.2

theorem refine_quasiIso [X.IsSeparated] [U.IsSeparated] {B : PairCover j}
    (r : Map A B (𝟙 X) (𝟙 U)) (hj : j ≫ sX = sU) :
    (r.chain hj hj (Category.id_comp _) (Category.id_comp _) (by simp)).IsQuasiIso :=
  KComplex.fibMap_isQuasiIso _ _ _ (refinementMap_isQuasiIso sX B.x A.x r.ix r.subx)
    (refinementMap_isQuasiIso sU B.u A.u r.iu r.subu)

end Map

variable [X.IsSeparated] [U.IsSeparated] [Y.IsSeparated] [V.IsSeparated]

/-- Transport from the specified covers to the canonical supported group. -/
def equiv (A : PairCover j) (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ) :
    (A.complex hj).H n ≃ₗ[K] H_dR_support hj hX hU n :=
  H_dR_support_equiv hj hX hU A.x A.u A.idx A.sub n

/-- Transport of the map on mapping fibers through the canonical equivalences. -/
def Map.map (r : Map A B f g) (hj : j ≫ sX = sU) (hi : i ≫ sY = sV)
    (hf : f ≫ sY = sX) (hg : g ≫ sV = sU) (h : g ≫ i = j ≫ f)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hY : Nonempty (FinAffineCover Y)) (hV : Nonempty (FinAffineCover V)) (n : ℤ) :
    H_dR_support hi hY hV n →ₗ[K] H_dR_support hj hX hU n :=
  (A.equiv hj hX hU n).toLinearMap ∘ₗ
    (r.chain hj hi hf hg h).mapH n ∘ₗ (B.equiv hi hY hV n).symm.toLinearMap

end PairCover
end HodgeComputer.CechDeRham
end

/-!
## Independence of compatible indices on a pair of covers

Append the source covers to themselves, duplicating the restriction index
on each copy. Two choices of compatible indices on a scheme square then give
one map from this larger pair. The two inclusions induce the same map on
supported cohomology since they split the same quasi-isomorphism.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeComputer.CechDeRham

universe u
variable {X U Y V : Scheme.{u}} {j : U ⟶ X} {i : V ⟶ Y} {f : X ⟶ Y} {g : U ⟶ V}

/-- Concatenate two indexed affine covers of the same scheme, retaining repeats. -/
def FinAffineCover.append (A B : FinAffineCover X) : FinAffineCover X where
  m := A.m + B.m
  open_ := Fin.append A.open_ B.open_
  isAffine k := by
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
    · rw [Fin.append_left]
      exact A.isAffine a
    · rw [Fin.append_right]
      exact B.isAffine b
  covers := by
    apply top_unique
    refine A.covers.ge.trans (iSup_le fun a ↦ ?_)
    exact (Fin.append_left A.open_ B.open_ a).ge.trans
      (le_iSup (Fin.append A.open_ B.open_) (Fin.castAdd B.m a))

namespace PairCover

/-- Append both covers, keeping each restriction index in its own summand. -/
def append (A B : PairCover j) : PairCover j where
  x := A.x.append B.x
  u := A.u.append B.u
  idx := Fin.append (Fin.castAdd B.x.m ∘ A.idx) (Fin.natAdd A.x.m ∘ B.idx)
  sub k := by
    dsimp only [FinAffineCover.append]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
    · simp only [Fin.append_left, Function.comp_apply]
      exact A.sub a
    · simp only [Fin.append_right, Function.comp_apply]
      exact B.sub b

/-- Include the first pair of charts in the concatenation. -/
def inl (A B : PairCover j) : Map A (A.append B) (𝟙 X) (𝟙 U) where
  ix := Fin.castAdd B.x.m
  iu := Fin.castAdd B.u.m
  subx a := (Fin.append_left A.x.open_ B.x.open_ a).ge
  subu a := (Fin.append_left A.u.open_ B.u.open_ a).ge
  comm := funext fun a ↦ (Fin.append_left (Fin.castAdd B.x.m ∘ A.idx)
    (Fin.natAdd A.x.m ∘ B.idx) a).symm

/-- Include the second pair of charts in the concatenation. -/
def inr (A B : PairCover j) : Map B (A.append B) (𝟙 X) (𝟙 U) where
  ix := Fin.natAdd A.x.m
  iu := Fin.natAdd A.u.m
  subx b := (Fin.append_right A.x.open_ B.x.open_ b).ge
  subu b := (Fin.append_right A.u.open_ B.u.open_ b).ge
  comm := funext fun b ↦ (Fin.append_right (Fin.castAdd B.x.m ∘ A.idx)
    (Fin.natAdd A.x.m ∘ B.idx) b).symm

namespace Map

variable {A A' : PairCover j} {B : PairCover i}

/-- Combine compatible choices for the same square on two source covers. -/
def append (r : Map A B f g) (t : Map A' B f g) : Map (A.append A') B f g where
  ix := Fin.append r.ix t.ix
  iu := Fin.append r.iu t.iu
  subx k := by
    dsimp only [PairCover.append, FinAffineCover.append]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
    · rw [Fin.append_left, Fin.append_left]
      exact r.subx a
    · rw [Fin.append_right, Fin.append_right]
      exact t.subx b
  subu k := by
    dsimp only [PairCover.append, FinAffineCover.append]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
    · rw [Fin.append_left, Fin.append_left]
      exact r.subu a
    · rw [Fin.append_right, Fin.append_right]
      exact t.subu b
  comm := by
    funext k
    dsimp only [PairCover.append, FinAffineCover.append, Function.comp_apply]
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
    · simp only [Fin.append_left, Function.comp_apply]
      exact congrFun r.comm a
    · simp only [Fin.append_right, Function.comp_apply]
      exact congrFun t.comm b

variable {K : Type u} [CommRing K]
  {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sV : V ⟶ Spec (CommRingCat.of K)}

/-- Pulling back along the first inclusion selects the first map. -/
theorem chain_inl_append (r : Map A B f g) (t : Map A' B f g)
    (hj : j ≫ sX = sU) (hi : i ≫ sY = sV)
    (hf : f ≫ sY = sX) (hg : g ≫ sV = sU) (h : g ≫ i = j ≫ f) :
    ((A.inl A').chain hj hj (Category.id_comp _) (Category.id_comp _) (by simp)).comp
      ((r.append t).chain hj hi hf hg h) = r.chain hj hi hf hg h := by
  rw [chain_comp]
  exact chain_congr _ _ _ _ _ _ _ _ _ _ (Category.id_comp f) (Category.id_comp g)
    (funext (Fin.append_left r.ix t.ix)) (funext (Fin.append_left r.iu t.iu))

/-- Pulling back along the second inclusion selects the second map. -/
theorem chain_inr_append (r : Map A B f g) (t : Map A' B f g)
    (hj : j ≫ sX = sU) (hi : i ≫ sY = sV)
    (hf : f ≫ sY = sX) (hg : g ≫ sV = sU) (h : g ≫ i = j ≫ f) :
    ((A.inr A').chain hj hj (Category.id_comp _) (Category.id_comp _) (by simp)).comp
      ((r.append t).chain hj hi hf hg h) = t.chain hj hi hf hg h := by
  rw [chain_comp]
  exact chain_congr _ _ _ _ _ _ _ _ _ _ (Category.id_comp f) (Category.id_comp g)
    (funext (Fin.append_right r.ix t.ix)) (funext (Fin.append_right r.iu t.iu))

variable [X.IsSeparated] [U.IsSeparated]

/-- Both inclusions split the refinement projecting to the original pair.
Surjectivity of that refinement on cohomology forces the splittings to agree. -/
theorem inl_eq_inr (A : PairCover j) (hj : j ≫ sX = sU) (n : ℤ) :
    ((A.inl A).chain hj hj (Category.id_comp _) (Category.id_comp _) (by simp)).mapH n =
      ((A.inr A).chain hj hj (Category.id_comp _) (Category.id_comp _) (by simp)).mapH n := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨w, rfl⟩ := ((A.id.append A.id).refine_quasiIso hj n).surjective z
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← KChainMap.mapH_comp,
    ← KChainMap.mapH_comp, chain_inl_append, chain_inr_append]

/-- The pullback on supported cohomology depends only on the scheme square.
In particular, any simultaneous refinements of the same two cover pairs induce
the same map. -/
theorem unique (r t : Map A B f g) (hj : j ≫ sX = sU) (hi : i ≫ sY = sV)
    (hf : f ≫ sY = sX) (hg : g ≫ sV = sU) (h : g ≫ i = j ≫ f) (n : ℤ) :
    (r.chain hj hi hf hg h).mapH n = (t.chain hj hi hf hg h).mapH n := by
  rw [← chain_inl_append r t hj hi hf hg h, ← chain_inr_append r t hj hi hf hg h,
    KChainMap.mapH_comp, KChainMap.mapH_comp, inl_eq_inr]

end Map
end PairCover
end HodgeComputer.CechDeRham
end

/-!
## Simultaneous refinement and the canonical support equivalence

On the intersection of two pairs one can compare both projections.
Independence of the index maps then identifies an arbitrary simultaneous
refinement with the equivalence used to define supported cohomology.
-/

noncomputable section
namespace HodgeComputer.CechDeRham.PairCover

open CategoryTheory AlgebraicGeometry
universe u

variable {X U : Scheme.{u}} {j : U ⟶ X} [X.IsSeparated] [U.IsSeparated]

/-- Intersect both covers and pair their ambient indices in the same order. -/
def inter (A B : PairCover j) : PairCover j where
  x := A.x.interCover B.x
  u := A.u.interCover B.u
  idx k := finProdFinEquiv (A.idx (finProdFinEquiv.symm k).1, B.idx (finProdFinEquiv.symm k).2)
  sub k := by
    dsimp only [FinAffineCover.interCover]
    simp only [Equiv.symm_apply_apply]
    exact fun _ h => ⟨A.sub _ h.1, B.sub _ h.2⟩

def left (A B : PairCover j) : Map (A.inter B) A (𝟙 X) (𝟙 U) :=
  ⟨A.x.interCoverLeft B.x, A.u.interCoverLeft B.u, A.x.interCoverLeft_le B.x,
    A.u.interCoverLeft_le B.u, funext fun _ => congrArg Prod.fst
      (Equiv.symm_apply_apply finProdFinEquiv _)⟩

def right (A B : PairCover j) : Map (A.inter B) B (𝟙 X) (𝟙 U) :=
  ⟨A.x.interCoverRight B.x, A.u.interCoverRight B.u, A.x.interCoverRight_le B.x,
    A.u.interCoverRight_le B.u, funext fun _ => congrArg Prod.snd
      (Equiv.symm_apply_apply finProdFinEquiv _)⟩

def standard (j : U ⟶ X) (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) :
    PairCover j :=
  let h := FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)
  ⟨_, h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

variable {K : Type u} [CommRing K]
  {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
  {A B C : PairCover j}

abbrev Map.ref (r : Map A B (𝟙 X) (𝟙 U)) (hj : j ≫ sX = sU) (n : ℤ) :=
  (r.chain hj hj (Category.id_comp _) (Category.id_comp _) (by simp)).mapH n

theorem Map.ref_comp (r : Map A B (𝟙 X) (𝟙 U)) (t : Map B C (𝟙 X) (𝟙 U))
    (r' : Map A C (𝟙 X) (𝟙 U)) (hj : j ≫ sX = sU) (n : ℤ) (z : (C.complex hj).H n) :
    r.ref hj n (t.ref hj n z) = r'.ref hj n z := by
  let m : Map A C (𝟙 X) (𝟙 U) :=
    ⟨t.ix ∘ r.ix, t.iu ∘ r.iu, fun a => (r.subx a).trans (t.subx _),
      fun a => (r.subu a).trans (t.subu _), (r.comp t).comm⟩
  unfold ref
  rw [← LinearMap.comp_apply, ← KChainMap.mapH_comp, chain_comp,
    chain_congr (r.comp t) m hj hj (by simp) (by simp) (by simp) (Category.id_comp _) (Category.id_comp _) (by simp)
      (Category.id_comp _) (Category.id_comp _) rfl rfl, unique m r' hj hj (Category.id_comp _) (Category.id_comp _) (by simp) n]

def transfer (A B : PairCover j) (hj : j ≫ sX = sU) (n : ℤ) :
    (A.complex hj).H n ≃ₗ[K] (B.complex hj).H n :=
  (((A.left B).refine_quasiIso hj).equiv n).trans
    (((A.right B).refine_quasiIso hj).equiv n).symm

theorem transfer_eq (A B : PairCover j) (hj : j ≫ sX = sU) (n : ℤ) :
    A.transfer B hj n = supportCoverIso hj A.x B.x A.u B.u A.idx A.sub B.idx B.sub n := by
  unfold supportCoverIso
  rfl

theorem transfer_apply (A B : PairCover j) (hj : j ≫ sX = sU) (n : ℤ)
    (z : (A.complex hj).H n) :
    (A.right B).ref hj n (A.transfer B hj n z) = (A.left B).ref hj n z :=
  (((A.right B).refine_quasiIso hj).equiv n).apply_symm_apply _

def Map.refComp (r : Map A B (𝟙 X) (𝟙 U)) (t : Map B C (𝟙 X) (𝟙 U)) :
    Map A C (𝟙 X) (𝟙 U) :=
  ⟨t.ix ∘ r.ix, t.iu ∘ r.iu, fun i => (r.subx i).trans (t.subx _),
    fun i => (r.subu i).trans (t.subu _), (r.comp t).comm⟩

theorem Map.ref_transfer (r : Map A B (𝟙 X) (𝟙 U)) (C : PairCover j)
    (hj : j ≫ sX = sU) (n : ℤ) (y : (B.complex hj).H n) :
    A.transfer C hj n (r.ref hj n y) = B.transfer C hj n y := by
  let a := (A.inter C).left (B.inter C)
  let b := (A.inter C).right (B.inter C)
  apply ((A.right C).refine_quasiIso hj n).injective
  apply (a.refine_quasiIso hj n).injective
  change a.ref hj n ((A.right C).ref hj n (A.transfer C hj n (r.ref hj n y))) =
    a.ref hj n ((A.right C).ref hj n (B.transfer C hj n y))
  rw [transfer_apply, ref_comp a (A.right C) (b.refComp (B.right C)),
    ← ref_comp b (B.right C) (b.refComp (B.right C)), transfer_apply,
    ref_comp b (B.left C) (b.refComp (B.left C)), ref_comp a (A.left C) (a.refComp (A.left C)),
    ref_comp _ r (b.refComp (B.left C))]

theorem Map.refine_map (r : Map A B (𝟙 X) (𝟙 U)) (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ) :
    r.map hj hj (Category.id_comp _) (Category.id_comp _) (by simp) hX hU hX hU n =
      LinearMap.id := by
  apply LinearMap.ext
  intro z
  obtain ⟨y, rfl⟩ := (B.equiv hj hX hU n).surjective z
  change A.equiv hj hX hU n (r.ref hj n ((B.equiv hj hX hU n).symm _)) = _
  rw [LinearEquiv.symm_apply_apply, LinearMap.id_apply]
  have hh := r.ref_transfer (standard j hX hU) hj n y
  rw [transfer_eq, transfer_eq] at hh
  exact hh

end HodgeComputer.CechDeRham.PairCover
end

/-!
## Pullbacks on supported cohomology independent of the cover pairs

Take intersections on both sides of the scheme square. The maps on these
common refinements agree with the two original maps after projection, since
the indices do not affect cohomology for a fixed pair of covers. Projection
induces the identity on the canonical groups.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeComputer.CechDeRham.PairCover.Map

universe u
variable {X U Y V Z W : Scheme.{u}} {j : U ⟶ X} {i : V ⟶ Y} {l : W ⟶ Z}
  {A A' : PairCover j} {B B' : PairCover i} {C : PairCover l}
  {f : X ⟶ Y} {g : U ⟶ V} {f' : Y ⟶ Z} {g' : V ⟶ W}
  [X.IsSeparated] [U.IsSeparated] [Y.IsSeparated] [V.IsSeparated]

/-- Choose both target charts on the intersections of the source charts. -/
def inter (r : Map A B f g) (t : Map A' B' f g) :
    Map (A.inter A') (B.inter B') f g where
  ix k := finProdFinEquiv (r.ix (finProdFinEquiv.symm k).1, t.ix (finProdFinEquiv.symm k).2)
  iu k := finProdFinEquiv (r.iu (finProdFinEquiv.symm k).1, t.iu (finProdFinEquiv.symm k).2)
  subx k := by
    dsimp only [PairCover.inter, FinAffineCover.interCover]
    simp only [Equiv.symm_apply_apply]
    intro x hx
    exact ⟨r.subx _ hx.1, t.subx _ hx.2⟩
  subu k := by
    dsimp only [PairCover.inter, FinAffineCover.interCover]
    simp only [Equiv.symm_apply_apply]
    intro x hx
    exact ⟨r.subu _ hx.1, t.subu _ hx.2⟩
  comm := by
    funext k
    dsimp only [PairCover.inter, FinAffineCover.interCover, Function.comp_def]
    simp only [Equiv.symm_apply_apply]
    exact congrArg finProdFinEquiv (Prod.ext (congrFun r.comm _) (congrFun t.comm _))

variable {K : Type u} [CommRing K]
  {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
  {sY : Y ⟶ Spec (CommRingCat.of K)} {sV : V ⟶ Spec (CommRingCat.of K)}
  {sZ : Z ⟶ Spec (CommRingCat.of K)} {sW : W ⟶ Spec (CommRingCat.of K)}

/-- Compatible squares compose on supported cohomology, with the same
intermediate pair of covers. -/
theorem map_comp [Z.IsSeparated] [W.IsSeparated] (r : Map A B f g) (t : Map B C f' g')
    (hj : j ≫ sX = sU) (hi : i ≫ sY = sV) (hl : l ≫ sZ = sW)
    (hf : f ≫ sY = sX) (hg : g ≫ sV = sU) (h : g ≫ i = j ≫ f)
    (hf' : f' ≫ sZ = sY) (hg' : g' ≫ sW = sV) (h' : g' ≫ l = i ≫ f')
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hY : Nonempty (FinAffineCover Y)) (hV : Nonempty (FinAffineCover V))
    (hZ : Nonempty (FinAffineCover Z)) (hW : Nonempty (FinAffineCover W)) (n : ℤ) :
    (r.map hj hi hf hg h hX hU hY hV n).comp (t.map hi hl hf' hg' h' hY hV hZ hW n) =
      (r.comp t).map hj hl (by rw [Category.assoc, hf', hf]) (by rw [Category.assoc, hg', hg])
        (by rw [Category.assoc, h', ← Category.assoc, h, Category.assoc]) hX hU hZ hW n := by
  unfold map
  rw [← chain_comp r t hj hi hl hf hg h hf' hg' h', KChainMap.mapH_comp]
  refine LinearMap.ext fun z ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

private theorem map_congr_fixed {f₁ : X ⟶ Y} {g₁ : U ⟶ V}
    (r : Map A B f g) (t : Map A B f₁ g₁)
    (hj : j ≫ sX = sU) (hi : i ≫ sY = sV)
    (hf : f ≫ sY = sX) (hg : g ≫ sV = sU) (h : g ≫ i = j ≫ f)
    (hf₁ : f₁ ≫ sY = sX) (hg₁ : g₁ ≫ sV = sU) (h₁ : g₁ ≫ i = j ≫ f₁)
    (ef : f = f₁) (eg : g = g₁)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hY : Nonempty (FinAffineCover Y)) (hV : Nonempty (FinAffineCover V)) (n : ℤ) :
    r.map hj hi hf hg h hX hU hY hV n = t.map hj hi hf₁ hg₁ h₁ hX hU hY hV n := by
  subst f₁ g₁
  unfold map
  rw [unique r t hj hi hf hg h n]

private theorem map_refine (r : Map A B f g) (t : Map A' B' f g)
    (a : Map A' A (𝟙 X) (𝟙 U)) (b : Map B' B (𝟙 Y) (𝟙 V))
    (hj : j ≫ sX = sU) (hi : i ≫ sY = sV)
    (hf : f ≫ sY = sX) (hg : g ≫ sV = sU) (h : g ≫ i = j ≫ f)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hY : Nonempty (FinAffineCover Y)) (hV : Nonempty (FinAffineCover V)) (n : ℤ) :
    r.map hj hi hf hg h hX hU hY hV n = t.map hj hi hf hg h hX hU hY hV n := by
  have he :
      (a.map hj hj (Category.id_comp _) (Category.id_comp _) (by simp) hX hU hX hU n).comp
        (r.map hj hi hf hg h hX hU hY hV n) =
      (t.map hj hi hf hg h hX hU hY hV n).comp
        (b.map hi hi (Category.id_comp _) (Category.id_comp _) (by simp) hY hV hY hV n) := by
    rw [map_comp, map_comp]
    exact map_congr_fixed _ _ _ _ _ _ _ _ _ _ (by simp) (by simp) _ _ _ _ _
  rwa [refine_map, refine_map, LinearMap.id_comp, LinearMap.comp_id] at he

/-- Any two choices of compatible covers and indices for a fixed square
induce the same pullback on supported cohomology. -/
theorem map_unique (r : Map A B f g) (t : Map A' B' f g)
    (hj : j ≫ sX = sU) (hi : i ≫ sY = sV)
    (hf : f ≫ sY = sX) (hg : g ≫ sV = sU) (h : g ≫ i = j ≫ f)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hY : Nonempty (FinAffineCover Y)) (hV : Nonempty (FinAffineCover V)) (n : ℤ) :
    r.map hj hi hf hg h hX hU hY hV n = t.map hj hi hf hg h hX hU hY hV n := by
  exact (map_refine r (r.inter t) (A.left A') (B.left B') hj hi hf hg h hX hU hY hV n).trans
    (map_refine t (r.inter t) (A.right A') (B.right B') hj hi hf hg h hX hU hY hV n).symm

/-- Pullbacks agree for propositionally equal scheme maps, allowing independent
choices of covers and compatible indices. -/
theorem map_congr {f₁ : X ⟶ Y} {g₁ : U ⟶ V} (r : Map A B f g) (t : Map A' B' f₁ g₁)
    (hj : j ≫ sX = sU) (hi : i ≫ sY = sV)
    (hf : f ≫ sY = sX) (hg : g ≫ sV = sU) (h : g ≫ i = j ≫ f)
    (hf₁ : f₁ ≫ sY = sX) (hg₁ : g₁ ≫ sV = sU) (h₁ : g₁ ≫ i = j ≫ f₁)
    (ef : f = f₁) (eg : g = g₁)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hY : Nonempty (FinAffineCover Y)) (hV : Nonempty (FinAffineCover V)) (n : ℤ) :
    r.map hj hi hf hg h hX hU hY hV n = t.map hj hi hf₁ hg₁ h₁ hX hU hY hV n := by
  subst f₁ g₁
  exact r.map_unique t hj hi hf hg h hX hU hY hV n

end HodgeComputer.CechDeRham.PairCover.Map
end
