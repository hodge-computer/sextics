import HodgeComputer.Constructions.CechDeRham.CartierPolynomial
import HodgeComputer.Constructions.CechDeRham.Local
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Frobenius squares for localizations and simple étale algebras

Newton correction squares a nilpotent polynomial residual. The lifting lemmas use
elementwise nilpotence of the kernel, without a finitely generated kernel hypothesis.
The canonical Frobenius square factors absolute Frobenius in both directions.
Localizations preserve the square, and localized polynomial quotients with invertible
coordinate derivative have the square, without monicity or perfectness assumptions.
Surjectivity is proved by adjoining a formal pure-power root, applying finite Newton
lifting, and descending the resulting simple root by its vanishing derivative.

For a polynomial Frobenius square, scalar extension transports the entire polynomial
de Rham contraction. Its cohomology equivalence is identified with intrinsic inverse
Cartier, giving natural Cartier operators, explicit top-degree primitives, and the
coordinate residue formula.
-/

set_option autoImplicit false

noncomputable section

namespace HodgeComputer.CechDeRham

universe u v

section Newton

variable {S T : Type*} [CommRing S] [CommRing T]

/-- One Newton correction squares the residual, with no division by a nonunit. -/
lemma cartier_newton_step (f : Polynomial S) (x : S) (u : Sˣ)
    (hu : (u : S) = f.derivative.eval x) :
    ∃ c : S, f.eval (x - f.eval x * ↑(u⁻¹)) = c * f.eval x ^ 2 := by
  obtain ⟨c, hc⟩ := f.exists_mul_sq_add_linear_part_eq_eval_add x
    (-f.eval x * ↑(u⁻¹))
  refine ⟨c * (↑(u⁻¹) : S) ^ 2, ?_⟩
  have hcancel : f.derivative.eval x * (-f.eval x * ↑(u⁻¹)) = -f.eval x := by
    rw [← hu]
    calc
      _ = -f.eval x * ((u : S) * ↑(u⁻¹)) := by ring
      _ = _ := by rw [Units.mul_inv]; ring
  rw [hcancel] at hc
  have he : x + -f.eval x * ↑(u⁻¹) = x - f.eval x * ↑(u⁻¹) := by ring
  rw [he] at hc
  calc
    _ = c * (-f.eval x * ↑(u⁻¹)) ^ 2 := by linear_combination -hc
    _ = _ := by ring

/-- A simple approximate root with nilpotent residual lifts in finitely many Newton steps.
The resulting root differs from the initial value by a multiple of its residual. -/
lemma cartier_newton_lift (f : Polynomial S) (x : S)
    (hx : IsNilpotent (f.eval x)) (hu : IsUnit (f.derivative.eval x)) :
    ∃ y : S, f.eval y = 0 ∧ f.eval x ∣ y - x := by
  obtain ⟨n, hn⟩ := hx
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases he : f.eval x = 0
    · exact ⟨x, he, by simp⟩
    have hnpos : 0 < n := by
      cases n with
      | zero =>
        have h10 : (1 : S) = 0 := by simpa using hn
        have hzero : f.eval x = 0 := by
          calc
            _ = f.eval x * 1 := (mul_one _).symm
            _ = 0 := by rw [h10, mul_zero]
        exact (he hzero).elim
      | succ n => omega
    have hn2 : 2 ≤ n := by
      by_contra h
      have : n = 1 := by omega
      subst n
      exact he (by simpa using hn)
    let u : Sˣ := hu.unit
    let z := x - f.eval x * ↑(u⁻¹)
    obtain ⟨c, hc⟩ := cartier_newton_step f x u hu.unit_spec
    have hzx : f.eval x ∣ z - x := by
      refine ⟨-↑(u⁻¹), ?_⟩
      dsimp [z]
      ring
    have hz_nil : IsNilpotent (z - x) := by
      obtain ⟨b, hb⟩ := hzx
      rw [hb]
      exact (Commute.all _ _).isNilpotent_mul_right ⟨n, hn⟩
    obtain ⟨b, hb⟩ := Polynomial.sub_dvd_eval_sub z x f.derivative
    have hder : IsNilpotent (f.derivative.eval z - f.derivative.eval x) := by
      rw [hb]
      exact (Commute.all _ _).isNilpotent_mul_right hz_nil
    have huz : IsUnit (f.derivative.eval z) := by
      have h := hder.isUnit_add_left_of_commute hu (Commute.all _ _)
      simpa only [add_sub_cancel] using h
    have hzn : f.eval z ^ (n - 1) = 0 := by
      change (f.eval (x - f.eval x * ↑(u⁻¹))) ^ (n - 1) = 0
      rw [hc, mul_pow, ← pow_mul, pow_eq_zero_of_le (by omega : n ≤ 2 * (n - 1)) hn,
        mul_zero]
    obtain ⟨y, hy, hzy⟩ := ih (n - 1) (by omega) z huz hzn
    refine ⟨y, hy, ?_⟩
    have hxz : f.eval x ∣ f.eval z := by
      change f.eval x ∣ f.eval (x - f.eval x * ↑(u⁻¹))
      rw [hc]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega : 2 ≠ 0)) _
    have hxy := dvd_add (dvd_trans hxz hzy) hzx
    simpa only [sub_add_sub_cancel] using hxy

/-- Units lift through a surjective map whose kernel consists of nilpotent elements. -/
lemma cartier_isUnit_of_map (q : S →+* T) (hq : Function.Surjective q)
    (hker : ∀ x, q x = 0 → IsNilpotent x) (x : S) (hx : IsUnit (q x)) : IsUnit x := by
  obtain ⟨y, hy⟩ := hq ↑(hx.unit⁻¹)
  have hnil : IsNilpotent (x * y - 1) := hker _ (by
    rw [map_sub, map_mul, map_one, hy]
    calc
      q x * ↑(hx.unit⁻¹) - 1 = (hx.unit : T) * ↑(hx.unit⁻¹) - 1 := by congr 2
      _ = 0 := by rw [Units.mul_inv, sub_self])
  have hunit : IsUnit (x * y) := by
    simpa only [sub_add_cancel] using hnil.isUnit_add_one
  exact isUnit_of_dvd_unit (dvd_mul_right x y) hunit

variable {P : Type*} [CommRing P] [Algebra P S] [Algebra P T]

/-- A standard étale map lifts across any surjection with elementwise nilpotent kernel.
The lift is constructed by the finite Newton argument on its distinguished coordinate. -/
lemma standardEtale_lift_of_nil_kernel (E : StandardEtalePair P) (q : S →ₐ[P] T)
    (hq : Function.Surjective q) (hker : ∀ x, q x = 0 → IsNilpotent x)
    (g : E.Ring →ₐ[P] T) : ∃ s : E.Ring →ₐ[P] S, q.comp s = g := by
  obtain ⟨x, hx⟩ := hq (g E.X)
  have hg : E.HasMap (g E.X) := E.hasMap_X.map g
  have hnil : IsNilpotent ((E.f.map (algebraMap P S)).eval x) := by
    apply hker
    simpa only [Polynomial.eval_map_algebraMap, ← Polynomial.aeval_algHom_apply, hx] using hg.1
  have hunit : IsUnit ((E.f.map (algebraMap P S)).derivative.eval x) := by
    apply cartier_isUnit_of_map q.toRingHom hq hker
    change IsUnit (q ((E.f.map (algebraMap P S)).derivative.eval x))
    simpa only [Polynomial.derivative_map, Polynomial.eval_map_algebraMap,
      ← Polynomial.aeval_algHom_apply, hx] using hg.isUnit_derivative_f
  obtain ⟨y, hy, hxy⟩ := cartier_newton_lift (E.f.map (algebraMap P S)) x hnil hunit
  have hqy : q y = g E.X := by
    obtain ⟨b, hb⟩ := hxy
    have hf : q ((E.f.map (algebraMap P S)).eval x) = 0 := by
      simpa only [Polynomial.eval_map_algebraMap, ← Polynomial.aeval_algHom_apply, hx] using hg.1
    have h := congrArg q hb
    rw [map_sub, map_mul, hf, zero_mul, sub_eq_zero] at h
    exact h.trans hx
  have hmap : E.HasMap y := by
    refine ⟨?_, ?_⟩
    · simpa only [Polynomial.eval_map_algebraMap] using hy
    · apply cartier_isUnit_of_map q.toRingHom hq hker
      change IsUnit (q (Polynomial.aeval y E.g))
      simpa only [← Polynomial.aeval_algHom_apply, hqy] using hg.2
  refine ⟨E.lift y hmap, E.hom_ext ?_⟩
  simpa only [AlgHom.comp_apply, StandardEtalePair.lift_X] using hqy

/-- A Frobenius factorization kills the `p`th power of each kernel element. -/
lemma frobenius_factorization_kernel (p : ℕ) (q : S →+* T) (j : T →+* S)
    (h : ∀ x, j (q x) = x ^ p) (x : S) (hx : q x = 0) : x ^ p = 0 := by
  rw [← h, hx, map_zero]

/-- A section of the relative Frobenius map is automatically its inverse once the
base ring and the Frobenius source generate the tensor algebra. -/
lemma frobenius_section_inverse (p : ℕ) (q : S →ₐ[P] T) (j : T →+* S)
    (hpow : ∀ x, j (q x) = x ^ p) (s : T →ₐ[P] S)
    (hs : q.comp s = AlgHom.id P T)
    (hgen : Algebra.adjoin P (Set.range j) = ⊤)
    (hqj : ∀ a, q (j a) = a ^ p) : s.comp q = AlgHom.id P S := by
  apply AlgHom.ext_of_adjoin_eq_top hgen
  rintro _ ⟨a, rfl⟩
  change s (q (j a)) = j a
  rw [hqj, map_pow, ← hpow]
  have ha : q (s a) = a := AlgHom.congr_fun hs a
  rw [ha]

end Newton

section PurePowerRoot

variable {S : Type*} [CommRing S] (p : ℕ) [Fact p.Prime] [CharP S p] (c : S)

/-- The derivative descends through a pure `p`th-root extension. -/
def purePowerRootDerivation :
    Derivation S (AdjoinRoot (Polynomial.X ^ p - Polynomial.C c))
      (AdjoinRoot (Polynomial.X ^ p - Polynomial.C c)) := by
  let d : Derivation S (Polynomial S) (Polynomial S) :=
    { __ := Polynomial.derivative
      map_one_eq_zero' := Polynomial.derivative_one
      leibniz' := fun f g ↦ by
        simpa only [smul_eq_mul, mul_comm, add_comm] using
          (Polynomial.derivative_mul (f := f) (g := g)) }
  refine Derivation.liftOfSurjective
    (f := AdjoinRoot.mkₐ (Polynomial.X ^ p - Polynomial.C c))
    (AdjoinRoot.mk_surjective) (d := d) ?_
  intro f hf
  obtain ⟨g, rfl⟩ := (AdjoinRoot.mk_eq_zero.mp hf)
  change AdjoinRoot.mk _ (Polynomial.derivative ((_ : Polynomial S) * g)) = 0
  have hd : Polynomial.derivative (Polynomial.X ^ p - Polynomial.C c : Polynomial S) = 0 := by
    simp [Polynomial.derivative_X_pow]
  rw [Polynomial.derivative_mul, hd, zero_mul, zero_add, map_mul,
    AdjoinRoot.mk_self, zero_mul]

omit [Fact p.Prime] in
@[simp]
lemma purePowerRootDerivation_mk (f : Polynomial S) :
    purePowerRootDerivation p c (AdjoinRoot.mk (Polynomial.X ^ p - Polynomial.C c) f) =
      AdjoinRoot.mk (Polynomial.X ^ p - Polynomial.C c) f.derivative := by
  unfold purePowerRootDerivation
  exact Derivation.liftOfSurjective_apply _ _ f

/-- A polynomial of degree less than `p` with zero derivative is constant. -/
lemma polynomial_eq_constant_of_degree_lt_prime (f : Polynomial S)
    (hf : f.degree < p) (hd : f.derivative = 0) : f = Polynomial.C (f.coeff 0) := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [Polynomial.coeff_C, ite_eq_right (Nat.succ_ne_zero n)]
    by_cases hn : n + 1 < p
    · have hu : IsUnit ((n + 1 : ℕ) : S) := by
        have hnz : IsUnit ((n + 1 : ℕ) : ZMod p) := by
          rw [ZMod.isUnit_iff_coprime, Nat.coprime_comm,
            (Fact.out : p.Prime).coprime_iff_not_dvd]
          exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) hn
        simpa using hnz.map (ZMod.castHom (dvd_refl p) S)
      have he := congrArg (fun g : Polynomial S ↦ g.coeff n) hd
      rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at he
      exact (hu.mul_left_inj).mp (by simpa using he)
    · exact Polynomial.coeff_eq_zero_of_degree_lt (hf.trans_le (by exact_mod_cast (by omega : p ≤ n + 1)))

/-- The constants are precisely the derivative kernel in a pure `p`th-root extension. -/
lemma purePowerRootDerivation_eq_zero_iff [Nontrivial S]
    (x : AdjoinRoot (Polynomial.X ^ p - Polynomial.C c)) :
    purePowerRootDerivation p c x = 0 ↔
      ∃ a : S, algebraMap S (AdjoinRoot (Polynomial.X ^ p - Polynomial.C c)) a = x := by
  constructor
  · intro hx
    let F : Polynomial S := Polynomial.X ^ p - Polynomial.C c
    have hF : F.Monic := Polynomial.monic_X_pow_sub_C c (Fact.out : p.Prime).ne_zero
    let f := AdjoinRoot.modByMonicHom hF x
    have hfx : AdjoinRoot.mk F f = x := AdjoinRoot.mk_leftInverse hF x
    have hdeg : f.degree < p := by
      obtain ⟨g, hg⟩ := AdjoinRoot.mk_surjective x
      dsimp [f]
      rw [← hg, AdjoinRoot.modByMonicHom_mk]
      simpa only [F, Polynomial.degree_X_pow_sub_C (Fact.out : p.Prime).pos] using
        Polynomial.degree_modByMonic_lt g hF
    have hd : f.derivative = 0 := by
      by_contra hne
      apply AdjoinRoot.mk_ne_zero_of_degree_lt hF hne
        ((Polynomial.degree_derivative_le (p := f)).trans_lt (by
          simpa only [F, Polynomial.degree_X_pow_sub_C (Fact.out : p.Prime).pos] using hdeg))
      exact (purePowerRootDerivation_mk p c f).symm.trans
        ((congrArg (purePowerRootDerivation p c) hfx).trans hx)
    refine ⟨f.coeff 0, ?_⟩
    rw [polynomial_eq_constant_of_degree_lt_prime p f hdeg hd] at hfx
    exact hfx
  · rintro ⟨a, rfl⟩
    exact Derivation.map_algebraMap _ _

/-- A simple root in a pure `p`th-root extension already belongs to the base ring. -/
lemma purePowerRoot_simple_root_descends [Nontrivial S]
    {P : Type*} [CommRing P] [Algebra P S] (E : StandardEtalePair P)
    (x : AdjoinRoot (Polynomial.X ^ p - Polynomial.C c)) (hx : E.HasMap x) :
    ∃ a : S, E.HasMap a ∧
      algebraMap S (AdjoinRoot (Polynomial.X ^ p - Polynomial.C c)) a = x := by
  let d := purePowerRootDerivation p c
  have hd : d x = 0 := by
    have h := congrArg (d.restrictScalars P) hx.1
    rw [Derivation.map_aeval, map_zero] at h
    exact (hx.isUnit_derivative_f E).mul_right_inj.mp (by
      simpa only [smul_eq_mul, mul_zero, Derivation.restrictScalars_apply] using h)
  obtain ⟨a, ha⟩ := (purePowerRootDerivation_eq_zero_iff p c x).mp hd
  have hF := Polynomial.monic_X_pow_sub_C c (Fact.out : p.Prime).ne_zero
  have hdeg : 0 < (Polynomial.X ^ p - Polynomial.C c : Polynomial S).degree := by
    rw [Polynomial.degree_X_pow_sub_C (Fact.out : p.Prime).pos]
    exact_mod_cast (Fact.out : p.Prime).pos
  have hinj := AdjoinRoot.of.injective_of_monic_of_degree_pos hF hdeg
  have : IsLocalHom (algebraMap S (AdjoinRoot (Polynomial.X ^ p - Polynomial.C c))) :=
    AdjoinRoot.isLocalHom_of_monic_of_degree_pos hF hdeg
  refine ⟨a, ⟨?_, ?_⟩, ha⟩
  · apply hinj
    change algebraMap S _ (Polynomial.aeval a E.f) = algebraMap S _ 0
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply, ha]
    exact hx.1
  · apply isUnit_of_map_unit (algebraMap S (AdjoinRoot (Polynomial.X ^ p - Polynomial.C c)))
    rw [← Polynomial.aeval_algebraMap_apply, ha]
    exact hx.2

end PurePowerRoot

section StandardEtaleSurjectivity

variable {P S : Type*} [CommRing P] [CommRing S] [Algebra P S]
variable (p : ℕ) [Fact p.Prime] [CharP S p] [Nontrivial S]

/-- A standard étale target cannot be a nontrivial pure Frobenius extension.
The proof adjoins a formal `p`th root, lifts by Newton iteration, and descends
the resulting simple root using the derivative on that free extension. -/
lemma standardEtale_surjective_of_frobenius_factorization (E : StandardEtalePair P)
    (q : S →ₐ[P] E.Ring) (j : E.Ring →+* S)
    (hSq : ∀ b, j (q b) = b ^ p) (hT : ∀ a, q (j a) = a ^ p) :
    Function.Surjective q := by
  let F : Polynomial S := Polynomial.X ^ p - Polynomial.C (j E.X)
  let D := AdjoinRoot F
  let qD : D →ₐ[P] E.Ring := AdjoinRoot.liftAlgHom F q E.X (by
    simp only [F, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    change E.X ^ p - q (j E.X) = 0
    rw [hT, sub_self])
  have hroot : qD (AdjoinRoot.root F) = E.X := AdjoinRoot.liftAlgHom_root F q E.X _
  have hcoef (b : S) : qD (algebraMap S D b) = q b :=
    AdjoinRoot.liftAlgHom_of F q E.X _ b
  let z : E.Ring := ↑(E.hasMap_X.2.unit⁻¹)
  let w : D := Polynomial.aeval (AdjoinRoot.root F) E.g ^ (p - 1) * algebraMap S D (j z)
  have hw : qD w = z := by
    change qD (Polynomial.aeval (AdjoinRoot.root F) E.g ^ (p - 1) *
      algebraMap S D (j z)) = z
    rw [map_mul, map_pow, ← Polynomial.aeval_algHom_apply, hroot, hcoef, hT]
    have hz : Polynomial.aeval E.X E.g * z = 1 := by
      exact (congrArg (fun b : E.Ring ↦ b * z) E.hasMap_X.2.unit_spec.symm).trans
        (Units.mul_inv E.hasMap_X.2.unit)
    calc
      _ = (Polynomial.aeval E.X E.g * z) ^ (p - 1) * z := by
        rw [mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
      _ = z := by rw [hz, one_pow, one_mul]
  have hsurj : Function.Surjective qD := by
    let raw : Polynomial (Polynomial P) →+* D :=
      Polynomial.eval₂RingHom (Polynomial.aeval (AdjoinRoot.root F)).toRingHom w
    have hraw : qD.toRingHom.comp raw =
        Ideal.Quotient.mk (Ideal.span {Polynomial.C E.f, Polynomial.X * Polynomial.C E.g - 1}) := by
      apply Polynomial.ringHom_ext'
      · apply Polynomial.ringHom_ext'
        · apply RingHom.ext
          intro b
          simp only [RingHom.comp_apply, raw, Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_C]
          exact (congrArg qD (Polynomial.aeval_C (AdjoinRoot.root F) b)).trans (qD.commutes b)
        · simp only [RingHom.comp_apply, raw, Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_C]
          exact (congrArg qD (Polynomial.aeval_X (R := P) (AdjoinRoot.root F))).trans hroot
      · simp only [RingHom.comp_apply, raw, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_X]
        change qD w = Ideal.Quotient.mk _ Polynomial.X
        exact hw.trans E.inv_aeval_X_g
    intro a
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨raw g, (RingHom.congr_fun hraw g).trans hg⟩
  let jD : E.Ring →+* D := (algebraMap S D).comp j
  have hfactor : jD.comp qD.toRingHom = algebraFrobenius S p D := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro b
      change algebraMap S D (j (qD (algebraMap S D b))) = (algebraMap S D b) ^ p
      rw [hcoef, hSq, map_pow]
    · change algebraMap S D (j (qD (AdjoinRoot.root F))) = AdjoinRoot.root F ^ p
      rw [hroot]
      have he := AdjoinRoot.eval₂_root F
      have he' : AdjoinRoot.root F ^ p - algebraMap S D (j E.X) = 0 := by
        change AdjoinRoot.root F ^ p - AdjoinRoot.of F (j E.X) = 0
        simpa only [F, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_C] using he
      exact (sub_eq_zero.mp he').symm
  have hker (x : D) (hx : qD x = 0) : IsNilpotent x := by
    refine ⟨p, ?_⟩
    exact frobenius_factorization_kernel p qD.toRingHom jD
      (fun y ↦ RingHom.congr_fun hfactor y) x hx
  obtain ⟨s, hs⟩ := standardEtale_lift_of_nil_kernel E qD hsurj hker (AlgHom.id P E.Ring)
  obtain ⟨a, ha, hax⟩ := purePowerRoot_simple_root_descends p (j E.X) E
    (s E.X) (E.hasMap_X.map s)
  let sectionMap := E.lift a ha
  have hsection : q.comp sectionMap = AlgHom.id P E.Ring := by
    apply E.hom_ext
    change q (sectionMap E.X) = E.X
    rw [StandardEtalePair.lift_X]
    exact (hcoef a).symm.trans ((congrArg qD hax).trans (AlgHom.congr_fun hs E.X))
  exact Function.RightInverse.surjective (fun x ↦ AlgHom.congr_fun hsection x)

end StandardEtaleSurjectivity

section LocalizedPolynomial

variable {P : Type*} [CommRing P] (f g : Polynomial P)

/-- The localized polynomial quotient, with no monicity assumption on its equation. -/
abbrev CartierSimpleAlgebra := Localization.Away (AdjoinRoot.mk f g)

/-- The distinguished coordinate of the localized polynomial quotient. -/
def CartierSimpleAlgebra.coordinate : CartierSimpleAlgebra f g :=
  algebraMap (AdjoinRoot f) (CartierSimpleAlgebra f g) (AdjoinRoot.root f)

lemma CartierSimpleAlgebra.aeval_coordinate (h : Polynomial P) :
    Polynomial.aeval (CartierSimpleAlgebra.coordinate f g) h =
      algebraMap (AdjoinRoot f) (CartierSimpleAlgebra f g) (AdjoinRoot.mk f h) := by
  rw [CartierSimpleAlgebra.coordinate, Polynomial.aeval_algebraMap_apply, AdjoinRoot.aeval_eq]

lemma CartierSimpleAlgebra.coordinate_relation :
    Polynomial.aeval (CartierSimpleAlgebra.coordinate f g) f = 0 := by
  rw [CartierSimpleAlgebra.aeval_coordinate, AdjoinRoot.mk_self, map_zero]

lemma CartierSimpleAlgebra.coordinate_unit :
    IsUnit (Polynomial.aeval (CartierSimpleAlgebra.coordinate f g) g) := by
  rw [CartierSimpleAlgebra.aeval_coordinate]
  exact IsLocalization.Away.algebraMap_isUnit (AdjoinRoot.mk f g)

/-- Evaluation on the quotient followed by inversion of its distinguished denominator. -/
def CartierSimpleAlgebra.lift {T : Type*} [CommRing T] [Algebra P T]
    (y : T) (hy : Polynomial.aeval y f = 0) (hgy : IsUnit (Polynomial.aeval y g)) :
    CartierSimpleAlgebra f g →ₐ[P] T :=
  IsLocalization.Away.liftAlgHom (AdjoinRoot.mk f g)
    (f := AdjoinRoot.liftAlgHom f (Algebra.ofId P T) y hy) (by
      exact (AdjoinRoot.liftAlgHom_mk f (Algebra.ofId P T) y hy g).symm ▸ hgy)

@[simp]
lemma CartierSimpleAlgebra.lift_coordinate {T : Type*} [CommRing T] [Algebra P T]
    (y : T) (hy : Polynomial.aeval y f = 0) (hgy : IsUnit (Polynomial.aeval y g)) :
    CartierSimpleAlgebra.lift f g y hy hgy (CartierSimpleAlgebra.coordinate f g) = y := by
  rw [CartierSimpleAlgebra.lift, CartierSimpleAlgebra.coordinate,
    IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
  exact AdjoinRoot.liftAlgHom_root f (Algebra.ofId P T) y hy

lemma CartierSimpleAlgebra.hom_ext {T : Type*} [CommRing T] [Algebra P T]
    {q s : CartierSimpleAlgebra f g →ₐ[P] T}
    (h : q (CartierSimpleAlgebra.coordinate f g) =
      s (CartierSimpleAlgebra.coordinate f g)) : q = s := by
  apply IsLocalization.algHom_ext (Submonoid.powers (AdjoinRoot.mk f g))
  apply AdjoinRoot.algHom_ext
  exact h

/-- Newton lifting for arbitrary simple localized polynomial presentations. -/
lemma CartierSimpleAlgebra.lift_of_nil_kernel
    (hf' : IsUnit (Polynomial.aeval (CartierSimpleAlgebra.coordinate f g) f.derivative))
    {S T : Type*} [CommRing S] [CommRing T] [Algebra P S] [Algebra P T]
    (q : S →ₐ[P] T) (hq : Function.Surjective q)
    (hker : ∀ x, q x = 0 → IsNilpotent x) (a : CartierSimpleAlgebra f g →ₐ[P] T) :
    ∃ s : CartierSimpleAlgebra f g →ₐ[P] S, q.comp s = a := by
  let xA := CartierSimpleAlgebra.coordinate f g
  obtain ⟨x, hx⟩ := hq (a xA)
  have hnil : IsNilpotent ((f.map (algebraMap P S)).eval x) := by
    apply hker
    rw [Polynomial.eval_map_algebraMap, ← Polynomial.aeval_algHom_apply, hx,
      Polynomial.aeval_algHom_apply, CartierSimpleAlgebra.coordinate_relation, map_zero]
  have hu : IsUnit ((f.map (algebraMap P S)).derivative.eval x) := by
    apply cartier_isUnit_of_map q.toRingHom hq hker
    change IsUnit (q ((f.map (algebraMap P S)).derivative.eval x))
    rw [Polynomial.derivative_map, Polynomial.eval_map_algebraMap,
      ← Polynomial.aeval_algHom_apply, hx, Polynomial.aeval_algHom_apply]
    exact hf'.map a
  obtain ⟨y, hy, hxy⟩ := cartier_newton_lift (f.map (algebraMap P S)) x hnil hu
  have hqy : q y = a xA := by
    obtain ⟨b, hb⟩ := hxy
    have hzero : q ((f.map (algebraMap P S)).eval x) = 0 := by
      rw [Polynomial.eval_map_algebraMap, ← Polynomial.aeval_algHom_apply, hx,
        Polynomial.aeval_algHom_apply, CartierSimpleAlgebra.coordinate_relation, map_zero]
    have h := congrArg q hb
    rw [map_sub, map_mul, hzero, zero_mul, sub_eq_zero] at h
    exact h.trans hx
  have hgy : IsUnit (Polynomial.aeval y g) := by
    apply cartier_isUnit_of_map q.toRingHom hq hker
    change IsUnit (q (Polynomial.aeval y g))
    rw [← Polynomial.aeval_algHom_apply, hqy, Polynomial.aeval_algHom_apply]
    exact (CartierSimpleAlgebra.coordinate_unit f g).map a
  refine ⟨CartierSimpleAlgebra.lift f g y (by
    simpa only [Polynomial.eval_map_algebraMap] using hy) hgy, ?_⟩
  apply CartierSimpleAlgebra.hom_ext
  simpa only [AlgHom.comp_apply, CartierSimpleAlgebra.lift_coordinate] using hqy

/-- Frobenius factorization is surjective for a simple localized polynomial algebra,
without requiring the defining polynomial to be monic. -/
lemma CartierSimpleAlgebra.surjective_of_frobenius_factorization
    (hf' : IsUnit (Polynomial.aeval (CartierSimpleAlgebra.coordinate f g) f.derivative))
    {S : Type*} [CommRing S] [Algebra P S] (p : ℕ) [Fact p.Prime] [CharP S p] [Nontrivial S]
    (q : S →ₐ[P] CartierSimpleAlgebra f g) (j : CartierSimpleAlgebra f g →+* S)
    (hSq : ∀ b, j (q b) = b ^ p) (hT : ∀ a, q (j a) = a ^ p) :
    Function.Surjective q := by
  let xA := CartierSimpleAlgebra.coordinate f g
  let F : Polynomial S := Polynomial.X ^ p - Polynomial.C (j xA)
  let D := AdjoinRoot F
  let qD : D →ₐ[P] CartierSimpleAlgebra f g := AdjoinRoot.liftAlgHom F q xA (by
    simp only [F, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    change xA ^ p - q (j xA) = 0
    rw [hT, sub_self])
  have hroot : qD (AdjoinRoot.root F) = xA := AdjoinRoot.liftAlgHom_root F q xA _
  have hcoef (b : S) : qD (algebraMap S D b) = q b :=
    AdjoinRoot.liftAlgHom_of F q xA _ b
  let u := (CartierSimpleAlgebra.coordinate_unit f g).unit
  let z : CartierSimpleAlgebra f g := ↑(u⁻¹)
  have hz : Polynomial.aeval xA g * z = 1 :=
    (congrArg (fun b : CartierSimpleAlgebra f g ↦ b * z)
      (CartierSimpleAlgebra.coordinate_unit f g).unit_spec.symm).trans (Units.mul_inv u)
  let w : D := Polynomial.aeval (AdjoinRoot.root F) g ^ (p - 1) * algebraMap S D (j z)
  have hw : qD w = z := by
    change qD (Polynomial.aeval (AdjoinRoot.root F) g ^ (p - 1) * algebraMap S D (j z)) = z
    rw [map_mul, map_pow, ← Polynomial.aeval_algHom_apply, hroot, hcoef, hT]
    calc
      _ = (Polynomial.aeval xA g * z) ^ (p - 1) * z := by
        rw [mul_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).one_le]
      _ = z := by rw [hz, one_pow, one_mul]
  have hsurj : Function.Surjective qD := by
    intro a
    obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, he⟩ :=
      IsLocalization.surj (Submonoid.powers (AdjoinRoot.mk f g)) a
    obtain ⟨b, rfl⟩ := AdjoinRoot.mk_surjective b
    refine ⟨Polynomial.aeval (AdjoinRoot.root F) b * w ^ n, ?_⟩
    rw [map_mul, map_pow, ← Polynomial.aeval_algHom_apply, hroot, hw]
    have he' : a * Polynomial.aeval xA g ^ n = Polynomial.aeval xA b := by
      simpa only [xA, map_pow, CartierSimpleAlgebra.aeval_coordinate] using he
    rw [← he', mul_assoc, ← mul_pow, hz, one_pow, mul_one]
  let jD : CartierSimpleAlgebra f g →+* D := (algebraMap S D).comp j
  have hfactor : jD.comp qD.toRingHom = algebraFrobenius S p D := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro b
      change algebraMap S D (j (qD (algebraMap S D b))) = (algebraMap S D b) ^ p
      rw [hcoef, hSq, map_pow]
    · change algebraMap S D (j (qD (AdjoinRoot.root F))) = AdjoinRoot.root F ^ p
      rw [hroot]
      have he' : AdjoinRoot.root F ^ p - algebraMap S D (j xA) = 0 := by
        change AdjoinRoot.root F ^ p - AdjoinRoot.of F (j xA) = 0
        simpa only [F, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
          Polynomial.eval₂_X, Polynomial.eval₂_C] using AdjoinRoot.eval₂_root F
      exact (sub_eq_zero.mp he').symm
  have hker (x : D) (hx : qD x = 0) : IsNilpotent x :=
    ⟨p, frobenius_factorization_kernel p qD.toRingHom jD
      (fun y ↦ RingHom.congr_fun hfactor y) x hx⟩
  obtain ⟨s, hs⟩ := CartierSimpleAlgebra.lift_of_nil_kernel f g hf' qD hsurj hker
    (AlgHom.id P (CartierSimpleAlgebra f g))
  let y := s xA
  have hy : Polynomial.aeval y f = 0 := by
    rw [Polynomial.aeval_algHom_apply, CartierSimpleAlgebra.coordinate_relation, map_zero]
  have hyg : IsUnit (Polynomial.aeval y g) := by
    rw [Polynomial.aeval_algHom_apply]
    exact (CartierSimpleAlgebra.coordinate_unit f g).map s
  have hyf' : IsUnit (Polynomial.aeval y f.derivative) := by
    rw [Polynomial.aeval_algHom_apply]
    exact hf'.map s
  have hdy : purePowerRootDerivation p (j xA) y = 0 := by
    have he := congrArg ((purePowerRootDerivation p (j xA)).restrictScalars P) hy
    rw [Derivation.map_aeval, map_zero] at he
    exact hyf'.mul_right_inj.mp (by
      simpa only [smul_eq_mul, mul_zero, Derivation.restrictScalars_apply] using he)
  obtain ⟨a, ha⟩ := (purePowerRootDerivation_eq_zero_iff p (j xA) y).mp hdy
  have hF : F.Monic := Polynomial.monic_X_pow_sub_C _ (Fact.out : p.Prime).ne_zero
  have hdeg : 0 < F.degree := by
    rw [Polynomial.degree_X_pow_sub_C (Fact.out : p.Prime).pos]
    exact_mod_cast (Fact.out : p.Prime).pos
  have hinj := AdjoinRoot.of.injective_of_monic_of_degree_pos hF hdeg
  have : IsLocalHom (algebraMap S D) := AdjoinRoot.isLocalHom_of_monic_of_degree_pos hF hdeg
  have haf : Polynomial.aeval a f = 0 := by
    apply hinj
    change algebraMap S D (Polynomial.aeval a f) = algebraMap S D 0
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply, ha]
    exact hy
  have hag : IsUnit (Polynomial.aeval a g) := by
    apply isUnit_of_map_unit (algebraMap S D)
    rw [← Polynomial.aeval_algebraMap_apply, ha]
    exact hyg
  let sectionMap := CartierSimpleAlgebra.lift f g a haf hag
  have hsection : q.comp sectionMap = AlgHom.id P (CartierSimpleAlgebra f g) := by
    apply CartierSimpleAlgebra.hom_ext
    change q (sectionMap xA) = xA
    rw [CartierSimpleAlgebra.lift_coordinate]
    exact (hcoef a).symm.trans ((congrArg qD ha).trans (AlgHom.congr_fun hs xA))
  exact Function.RightInverse.surjective (fun x ↦ AlgHom.congr_fun hsection x)

end LocalizedPolynomial

section FrobeniusSquare

variable (R : Type u) [CommRing R] (p : ℕ) [CharP R p] [Fact p.Prime]
variable {P A : Type v} [CommRing P] [Algebra R P] [CommRing A] [Algebra R A]

/-- The source of the relative Frobenius square for a coordinate map `P → A`. -/
def EtaleFrobTensor (φ : P →ₐ[R] A) : Type (max u v) :=
  letI : Algebra (FrobTwist R p P) (FrobTwist R p A) := (FrobTwist.map φ).toAlgebra
  letI : Algebra (FrobTwist R p P) P := (relFrob R p P).toAlgebra
  TensorProduct (FrobTwist R p P) (FrobTwist R p A) P

instance (φ : P →ₐ[R] A) : CommRing (EtaleFrobTensor R p φ) := by
  unfold EtaleFrobTensor
  infer_instance

/-- A pure tensor in the relative Frobenius square. -/
def EtaleFrobTensor.tmul (φ : P →ₐ[R] A) (a : FrobTwist R p A) (b : P) :
    EtaleFrobTensor R p φ :=
  letI : Algebra (FrobTwist R p P) (FrobTwist R p A) := (FrobTwist.map φ).toAlgebra
  letI : Algebra (FrobTwist R p P) P := (relFrob R p P).toAlgebra
  TensorProduct.tmul (FrobTwist R p P) a b

/-- The twisted-algebra factor of a Frobenius square. -/
def EtaleFrobTensor.includeLeft (φ : P →ₐ[R] A) :
    FrobTwist R p A →+* EtaleFrobTensor R p φ := by
  letI : Algebra (FrobTwist R p P) (FrobTwist R p A) := (FrobTwist.map φ).toAlgebra
  letI : Algebra (FrobTwist R p P) P := (relFrob R p P).toAlgebra
  exact Algebra.TensorProduct.includeLeftRingHom

/-- The coordinate factor of a Frobenius square. -/
def EtaleFrobTensor.includeRight (φ : P →ₐ[R] A) : P →+* EtaleFrobTensor R p φ := by
  letI : Algebra (FrobTwist R p P) (FrobTwist R p A) := (FrobTwist.map φ).toAlgebra
  letI : Algebra (FrobTwist R p P) P := (relFrob R p P).toAlgebra
  exact Algebra.TensorProduct.includeRight.toRingHom

instance EtaleFrobTensor.coordinateAlgebra (φ : P →ₐ[R] A) :
    Algebra P (EtaleFrobTensor R p φ) := (EtaleFrobTensor.includeRight R p φ).toAlgebra

@[simp]
lemma EtaleFrobTensor.includeLeft_apply (φ : P →ₐ[R] A) (a : FrobTwist R p A) :
    EtaleFrobTensor.includeLeft R p φ a = EtaleFrobTensor.tmul R p φ a 1 := rfl

@[simp]
lemma EtaleFrobTensor.includeRight_apply (φ : P →ₐ[R] A) (b : P) :
    EtaleFrobTensor.includeRight R p φ b = EtaleFrobTensor.tmul R p φ 1 b := rfl

/-- Additive induction on the pure tensors of a Frobenius square. -/
@[elab_as_elim]
lemma EtaleFrobTensor.induction_on (φ : P →ₐ[R] A)
    {Q : EtaleFrobTensor R p φ → Prop} (x : EtaleFrobTensor R p φ)
    (pure : ∀ a b, Q (EtaleFrobTensor.tmul R p φ a b))
    (add : ∀ x y, Q x → Q y → Q (x + y)) : Q x := by
  let : Algebra (FrobTwist R p P) (FrobTwist R p A) := (FrobTwist.map φ).toAlgebra
  let : Algebra (FrobTwist R p P) P := (relFrob R p P).toAlgebra
  exact TensorProduct.inductionOn x pure add

lemma EtaleFrobTensor.tmul_eq_mul (φ : P →ₐ[R] A) (a : FrobTwist R p A) (b : P) :
    EtaleFrobTensor.tmul R p φ a b =
      EtaleFrobTensor.includeLeft R p φ a * EtaleFrobTensor.includeRight R p φ b := by
  let : Algebra (FrobTwist R p P) (FrobTwist R p A) := (FrobTwist.map φ).toAlgebra
  let : Algebra (FrobTwist R p P) P := (relFrob R p P).toAlgebra
  change TensorProduct.tmul (FrobTwist R p P) a b =
    TensorProduct.tmul (FrobTwist R p P) a (1 : P) *
      TensorProduct.tmul (FrobTwist R p P) (1 : FrobTwist R p A) b
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- The defining balance relation of the Frobenius-square tensor product. -/
lemma EtaleFrobTensor.includeLeft_map (φ : P →ₐ[R] A) (c : FrobTwist R p P) :
    EtaleFrobTensor.includeLeft R p φ (FrobTwist.map φ c) =
      EtaleFrobTensor.includeRight R p φ (relFrob R p P c) := by
  let leftAction : Algebra (FrobTwist R p P) (FrobTwist R p A) :=
    (FrobTwist.map φ).toAlgebra
  let : Module (FrobTwist R p P) (FrobTwist R p A) := leftAction.toModule
  let rightAction : Algebra (FrobTwist R p P) P := (relFrob R p P).toAlgebra
  let : Module (FrobTwist R p P) P := rightAction.toModule
  have : TensorProduct.CompatibleSMul (FrobTwist R p P) (FrobTwist R p P)
      (FrobTwist R p A) P :=
    ⟨fun a b c ↦ Quotient.sound' <| AddConGen.Rel.of _ _ <|
      TensorProduct.Eqv.of_smul a b c⟩
  have h := TensorProduct.smul_tmul (R := FrobTwist R p P) c
    (1 : FrobTwist R p A) (1 : P)
  change EtaleFrobTensor.tmul R p φ (FrobTwist.map φ c * 1) 1 =
    EtaleFrobTensor.tmul R p φ 1 (relFrob R p P c * 1) at h
  simpa only [mul_one, EtaleFrobTensor.includeLeft_apply,
    EtaleFrobTensor.includeRight_apply] using h

/-- Ring-valued universal property, retaining the explicit coordinate map. -/
def EtaleFrobTensor.lift (φ : P →ₐ[R] A) {S : Type*} [CommRing S]
    (left : FrobTwist R p A →+* S) (right : P →+* S)
    (h : ∀ c, left (FrobTwist.map φ c) = right (relFrob R p P c)) :
    EtaleFrobTensor R p φ →+* S := by
  letI : Algebra (FrobTwist R p P) (FrobTwist R p A) := (FrobTwist.map φ).toAlgebra
  letI : Algebra (FrobTwist R p P) P := (relFrob R p P).toAlgebra
  letI : Algebra (FrobTwist R p P) S := (right.comp (relFrob R p P).toRingHom).toAlgebra
  exact (Algebra.TensorProduct.lift
    { __ := left, commutes' := h }
    { __ := right, commutes' := fun _ ↦ rfl }
    (fun _ _ ↦ Commute.all _ _)).toRingHom

@[simp]
lemma EtaleFrobTensor.lift_tmul (φ : P →ₐ[R] A) {S : Type*} [CommRing S]
    (left : FrobTwist R p A →+* S) (right : P →+* S)
    (h : ∀ c, left (FrobTwist.map φ c) = right (relFrob R p P c))
    (a : FrobTwist R p A) (b : P) :
    EtaleFrobTensor.lift R p φ left right h (EtaleFrobTensor.tmul R p φ a b) =
      left a * right b := rfl

/-- The canonical map `A⁽ᵖ⁾ ⊗[P⁽ᵖ⁾] P → A`, before any étaleness assertion. -/
def etaleFrobeniusMap (φ : P →ₐ[R] A) : EtaleFrobTensor R p φ →+* A := by
  letI : Algebra (FrobTwist R p P) (FrobTwist R p A) := (FrobTwist.map φ).toAlgebra
  letI : Algebra (FrobTwist R p P) P := (relFrob R p P).toAlgebra
  letI : Algebra (FrobTwist R p P) A := (φ.comp (relFrob R p P)).toAlgebra
  let left : FrobTwist R p A →ₐ[FrobTwist R p P] A :=
    { __ := (relFrob R p A).toRingHom
      commutes' c := AlgHom.congr_fun (FrobTwist.relFrob_natural φ) c }
  let right : P →ₐ[FrobTwist R p P] A :=
    { __ := φ.toRingHom
      commutes' _ := rfl }
  exact (Algebra.TensorProduct.lift left right (fun _ _ ↦ Commute.all _ _)).toRingHom

@[simp]
lemma etaleFrobeniusMap_tmul (φ : P →ₐ[R] A) (a : FrobTwist R p A) (b : P) :
    etaleFrobeniusMap R p φ (EtaleFrobTensor.tmul R p φ a b) =
      relFrob R p A a * φ b := rfl

/-- The canonical Frobenius-square map, with its coordinate-algebra structure. -/
def frobSquareMap (φ : P →ₐ[R] A) :
    letI : Algebra P A := φ.toAlgebra
    EtaleFrobTensor R p φ →ₐ[P] A := by
  letI : Algebra P A := φ.toAlgebra
  exact
    { __ := etaleFrobeniusMap R p φ
      commutes' b := by
        change relFrob R p A 1 * φ b = φ b
        rw [map_one, one_mul] }

/-- The ring map from the original algebra into the twice-twisted square. -/
def etaleFrobeniusSource (φ : P →ₐ[R] A) : A →+* EtaleFrobTensor R p φ :=
  (EtaleFrobTensor.includeLeft R p φ).comp (FrobTwist.includeLeft R p A)

@[simp]
lemma etaleFrobeniusMap_source (φ : P →ₐ[R] A) (a : A) :
    etaleFrobeniusMap R p φ (etaleFrobeniusSource R p φ a) = a ^ p := by
  change relFrob R p A (FrobTwist.tmul R p A a 1) * φ 1 = a ^ p
  rw [relFrob, FrobTwist.relFrob_tmul, one_smul, map_one, mul_one]

/-- On coordinates, the source map is the `p`th power of the coordinate inclusion. -/
lemma etaleFrobeniusSource_coordinate (φ : P →ₐ[R] A) (b : P) :
    etaleFrobeniusSource R p φ (φ b) = EtaleFrobTensor.includeRight R p φ (b ^ p) := by
  have h := EtaleFrobTensor.includeLeft_map R p φ (FrobTwist.includeLeft R p P b)
  simpa only [etaleFrobeniusSource, RingHom.comp_apply, FrobTwist.includeLeft_apply,
    FrobTwist.map_tmul, relFrob, FrobTwist.relFrob_tmul, one_smul] using h

/-- The two Frobenius-square maps factor absolute Frobenius on the tensor algebra. -/
lemma etaleFrobeniusSource_map (φ : P →ₐ[R] A) (x : EtaleFrobTensor R p φ) :
    etaleFrobeniusSource R p φ (etaleFrobeniusMap R p φ x) = x ^ p := by
  induction x using EtaleFrobTensor.induction_on with
  | pure a b =>
    rw [etaleFrobeniusMap_tmul, map_mul, etaleFrobeniusSource_coordinate]
    have ha : etaleFrobeniusSource R p φ (relFrob R p A a) =
        EtaleFrobTensor.includeLeft R p φ a ^ p := by
      change EtaleFrobTensor.includeLeft R p φ
        (FrobTwist.includeLeft R p A (relFrob R p A a)) = _
      rw [FrobTwist.includeLeft_relFrob, map_pow]
    rw [ha, map_pow, EtaleFrobTensor.tmul_eq_mul, mul_pow]
  | add x y hx hy =>
    have hp : (p : EtaleFrobTensor R p φ) = 0 := by
      rw [← map_natCast (EtaleFrobTensor.includeRight R p φ),
        algebra_prime_eq_zero R p P, map_zero]
    rw [map_add, map_add, hx, hy, add_pow_prime_eq (Fact.out : p.Prime), hp]
    simp

/-- Every kernel element is killed by its `p`th power. -/
lemma etaleFrobeniusMap_kernel_pow (φ : P →ₐ[R] A)
    (x : EtaleFrobTensor R p φ) (hx : etaleFrobeniusMap R p φ x = 0) : x ^ p = 0 :=
  frobenius_factorization_kernel p (etaleFrobeniusMap R p φ)
    (etaleFrobeniusSource R p φ) (etaleFrobeniusSource_map R p φ) x hx

/-- External base coefficients in the left tensor factor belong to the coordinate factor. -/
lemma EtaleFrobTensor.includeLeft_algebraMap (φ : P →ₐ[R] A) (r : R) :
    EtaleFrobTensor.includeLeft R p φ (algebraMap R (FrobTwist R p A) r) =
      EtaleFrobTensor.includeRight R p φ (algebraMap R P r) := by
  have h := EtaleFrobTensor.includeLeft_map R p φ (algebraMap R (FrobTwist R p P) r)
  simpa only [AlgHom.commutes] using h

/-- Double pure tensors are products of a Frobenius source and a coordinate coefficient. -/
lemma EtaleFrobTensor.double_tmul (φ : P →ₐ[R] A) (a : A) (r : R) (b : P) :
    EtaleFrobTensor.tmul R p φ (FrobTwist.tmul R p A a r) b =
      etaleFrobeniusSource R p φ a *
        EtaleFrobTensor.includeRight R p φ (algebraMap R P r * b) := by
  rw [EtaleFrobTensor.tmul_eq_mul, FrobTwist.tmul_eq_smul, Algebra.smul_def,
    map_mul, EtaleFrobTensor.includeLeft_algebraMap, map_mul]
  change _ * etaleFrobeniusSource R p φ a * _ = _
  ring

/-- Coordinates and the Frobenius source generate the whole square. -/
lemma etaleFrobeniusSource_adjoin (φ : P →ₐ[R] A) :
    Algebra.adjoin P (Set.range (etaleFrobeniusSource R p φ)) = ⊤ := by
  apply top_unique
  intro x hx
  clear hx
  induction x using EtaleFrobTensor.induction_on with
  | pure a b =>
    induction a using FrobTwist.induction_on with
    | pure a r =>
      rw [EtaleFrobTensor.double_tmul]
      exact mul_mem (Algebra.subset_adjoin ⟨a, rfl⟩)
        ((Algebra.adjoin P (Set.range (etaleFrobeniusSource R p φ))).algebraMap_mem _)
    | add a c ha hc =>
      have hadd : EtaleFrobTensor.tmul R p φ (a + c) b =
          EtaleFrobTensor.tmul R p φ a b + EtaleFrobTensor.tmul R p φ c b := by
        simp only [EtaleFrobTensor.tmul_eq_mul, map_add, add_mul]
      rw [hadd]
      exact add_mem ha hc
  | add x y hx hy => exact add_mem hx hy

/-- A section is automatically the two-sided inverse of the Frobenius-square map. -/
lemma frobSquareMap_section_inverse (φ : P →ₐ[R] A) :
    letI : Algebra P A := φ.toAlgebra
    ∀ s : A →ₐ[P] EtaleFrobTensor R p φ,
      (frobSquareMap R p φ).comp s = AlgHom.id P A →
        s.comp (frobSquareMap R p φ) = AlgHom.id P (EtaleFrobTensor R p φ) := by
  let : Algebra P A := φ.toAlgebra
  intro s hs
  exact frobenius_section_inverse p (frobSquareMap R p φ) (etaleFrobeniusSource R p φ)
    (etaleFrobeniusSource_map R p φ) s hs (etaleFrobeniusSource_adjoin R p φ)
    (etaleFrobeniusMap_source R p φ)

/-- Functoriality of the relative Frobenius-square tensor algebra. -/
def EtaleFrobTensor.map {B : Type v} [CommRing B] [Algebra R B]
    (φ : P →ₐ[R] A) (f : A →ₐ[R] B) :
    EtaleFrobTensor R p φ →+* EtaleFrobTensor R p (f.comp φ) :=
  EtaleFrobTensor.lift R p φ
    ((EtaleFrobTensor.includeLeft R p (f.comp φ)).comp (FrobTwist.map f).toRingHom)
    (EtaleFrobTensor.includeRight R p (f.comp φ)) (fun c ↦ by
      change EtaleFrobTensor.includeLeft R p (f.comp φ)
        (FrobTwist.map f (FrobTwist.map φ c)) = _
      rw [← AlgHom.comp_apply, ← FrobTwist.map_comp]
      exact EtaleFrobTensor.includeLeft_map R p (f.comp φ) c)

@[simp]
lemma EtaleFrobTensor.map_tmul {B : Type v} [CommRing B] [Algebra R B]
    (φ : P →ₐ[R] A) (f : A →ₐ[R] B) (a : FrobTwist R p A) (b : P) :
    EtaleFrobTensor.map R p φ f (EtaleFrobTensor.tmul R p φ a b) =
      EtaleFrobTensor.tmul R p (f.comp φ) (FrobTwist.map f a) b := by
  rw [EtaleFrobTensor.map, EtaleFrobTensor.lift_tmul,
    EtaleFrobTensor.tmul_eq_mul]
  rfl

@[simp]
lemma EtaleFrobTensor.map_includeRight {B : Type v} [CommRing B] [Algebra R B]
    (φ : P →ₐ[R] A) (f : A →ₐ[R] B) (b : P) :
    EtaleFrobTensor.map R p φ f (EtaleFrobTensor.includeRight R p φ b) =
      EtaleFrobTensor.includeRight R p (f.comp φ) b := by
  simp only [EtaleFrobTensor.includeRight_apply, EtaleFrobTensor.map_tmul, map_one]

/-- The canonical square maps commute with algebra maps. -/
lemma etaleFrobeniusMap_natural {B : Type v} [CommRing B] [Algebra R B]
    (φ : P →ₐ[R] A) (f : A →ₐ[R] B) (x : EtaleFrobTensor R p φ) :
    etaleFrobeniusMap R p (f.comp φ) (EtaleFrobTensor.map R p φ f x) =
      f (etaleFrobeniusMap R p φ x) := by
  induction x using EtaleFrobTensor.induction_on with
  | pure a b =>
    rw [EtaleFrobTensor.map_tmul, etaleFrobeniusMap_tmul, etaleFrobeniusMap_tmul,
      map_mul]
    exact congrArg (fun z ↦ z * f (φ b))
      (AlgHom.congr_fun (FrobTwist.relFrob_natural f) a)
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The relative Frobenius-square hypothesis concerns only the canonical algebraic map.
It includes no assumption about Cartier, cohomology, or a contracting homotopy. -/
class HasEtaleFrobSquare (φ : P →ₐ[R] A) : Prop where
  bijective : Function.Bijective (etaleFrobeniusMap R p φ)

/-- The ring equivalence determined by a verified relative Frobenius square. -/
def etaleFrobeniusEquiv (φ : P →ₐ[R] A) [HasEtaleFrobSquare R p φ] :
    EtaleFrobTensor R p φ ≃+* A :=
  RingEquiv.ofBijective (etaleFrobeniusMap R p φ) (HasEtaleFrobSquare.bijective (φ := φ))

/-- The verified Frobenius square as an equivalence of coordinate algebras. -/
def frobSquareEquiv (φ : P →ₐ[R] A) [HasEtaleFrobSquare R p φ] :
    letI : Algebra P A := φ.toAlgebra
    EtaleFrobTensor R p φ ≃ₐ[P] A := by
  letI : Algebra P A := φ.toAlgebra
  exact AlgEquiv.ofBijective (frobSquareMap R p φ) (HasEtaleFrobSquare.bijective (φ := φ))

@[simp]
lemma frobSquareEquiv_apply (φ : P →ₐ[R] A) [HasEtaleFrobSquare R p φ]
    (x : EtaleFrobTensor R p φ) : frobSquareEquiv R p φ x = etaleFrobeniusMap R p φ x := rfl

@[simp]
lemma etaleFrobeniusEquiv_tmul (φ : P →ₐ[R] A) [HasEtaleFrobSquare R p φ]
    (a : FrobTwist R p A) (b : P) :
    etaleFrobeniusEquiv R p φ (EtaleFrobTensor.tmul R p φ a b) =
      relFrob R p A a * φ b := rfl

/-- It suffices to construct a section preserving the coordinate factor. -/
lemma hasEtaleFrobSquare_of_section (φ : P →ₐ[R] A)
    (s : A →+* EtaleFrobTensor R p φ)
    (hs : ∀ a, etaleFrobeniusMap R p φ (s a) = a)
    (hbase : ∀ b, s (φ b) = EtaleFrobTensor.includeRight R p φ b) :
    HasEtaleFrobSquare R p φ := by
  let : Algebra P A := φ.toAlgebra
  let sectionMap : A →ₐ[P] EtaleFrobTensor R p φ :=
    { __ := s, commutes' := hbase }
  have hr : (frobSquareMap R p φ).comp sectionMap = AlgHom.id P A := AlgHom.ext hs
  have hl := frobSquareMap_section_inverse R p φ sectionMap hr
  exact ⟨⟨Function.LeftInverse.injective (fun x ↦ AlgHom.congr_fun hl x),
    Function.RightInverse.surjective hs⟩⟩

/-- Standard étale coordinate algebras have a relative Frobenius square. -/
theorem hasEtaleFrobSquare_standardEtale (φ : P →ₐ[R] A) :
    letI : Algebra P A := φ.toAlgebra
    Algebra.IsStandardEtale P A → HasEtaleFrobSquare R p φ := by
  let : Algebra P A := φ.toAlgebra
  intro hEtale
  let B := EtaleFrobTensor R p φ
  let q : B →ₐ[P] A := frobSquareMap R p φ
  let j : A →+* B := etaleFrobeniusSource R p φ
  rcases subsingleton_or_nontrivial B with hB | hB
  · have hA : Subsingleton A := q.toRingHom.codomain_trivial
    exact ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun a ↦ ⟨0, Subsingleton.elim _ _⟩⟩⟩
  · have hp : (p : B) = 0 := by
      rw [← map_natCast (EtaleFrobTensor.includeRight R p φ),
        algebra_prime_eq_zero R p P, map_zero]
    have : CharP B p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hp
    let E : StandardEtalePresentation P A :=
      hEtale.nonempty_standardEtalePresentation.some
    let e := E.equivRing
    let qE : B →ₐ[P] E.P.Ring := e.toAlgHom.comp q
    let jE : E.P.Ring →+* B := j.comp e.symm.toRingHom
    have hSq (b : B) : jE (qE b) = b ^ p := by
      change j (e.symm (e (q b))) = b ^ p
      rw [e.symm_apply_apply]
      exact etaleFrobeniusSource_map R p φ b
    have hT (a : E.P.Ring) : qE (jE a) = a ^ p := by
      change e (etaleFrobeniusMap R p φ (etaleFrobeniusSource R p φ (e.symm a))) = a ^ p
      rw [etaleFrobeniusMap_source, map_pow, e.apply_symm_apply]
    have hsurjE := standardEtale_surjective_of_frobenius_factorization p E.P qE jE hSq hT
    have hsurj : Function.Surjective q := by
      intro a
      obtain ⟨b, hb⟩ := hsurjE (e a)
      exact ⟨b, e.injective hb⟩
    have hker (b : B) (hb : q b = 0) : IsNilpotent b :=
      ⟨p, etaleFrobeniusMap_kernel_pow R p φ b hb⟩
    obtain ⟨sE, hsE⟩ := standardEtale_lift_of_nil_kernel E.P q hsurj hker e.symm.toAlgHom
    let s := sE.comp e.toAlgHom
    have hs : q.comp s = AlgHom.id P A := by
      ext a
      change q (sE (e a)) = a
      exact (AlgHom.congr_fun hsE (e a)).trans (e.symm_apply_apply a)
    exact hasEtaleFrobSquare_of_section R p φ s.toRingHom
      (fun a ↦ AlgHom.congr_fun hs a) (fun b ↦ s.commutes b)

/-- The localized hypersurface presentation has a Frobenius square whenever its
coordinate derivative is a unit. No monicity or perfectness is required. -/
theorem hasEtaleFrobSquare_localizedPolynomial (f g : Polynomial P)
    (hf' : IsUnit (Polynomial.aeval (CartierSimpleAlgebra.coordinate f g) f.derivative)) :
    HasEtaleFrobSquare R p (Algebra.algHom R P (CartierSimpleAlgebra f g)) := by
  let A := CartierSimpleAlgebra f g
  let φ : P →ₐ[R] A := Algebra.algHom R P A
  let B := EtaleFrobTensor R p φ
  let q : B →ₐ[P] A :=
    { __ := etaleFrobeniusMap R p φ
      commutes' b := by
        change relFrob R p A 1 * φ b = φ b
        rw [map_one, one_mul] }
  let j := etaleFrobeniusSource R p φ
  rcases subsingleton_or_nontrivial B with hB | hB
  · have : Subsingleton A := q.toRingHom.codomain_trivial
    exact ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun a ↦ ⟨0, Subsingleton.elim _ _⟩⟩⟩
  · have hp : (p : B) = 0 := by
      rw [← map_natCast (EtaleFrobTensor.includeRight R p φ),
        algebra_prime_eq_zero R p P, map_zero]
    have : CharP B p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr hp
    have hsurj := CartierSimpleAlgebra.surjective_of_frobenius_factorization f g hf' p q j
      (etaleFrobeniusSource_map R p φ) (etaleFrobeniusMap_source R p φ)
    have hker (b : B) (hb : q b = 0) : IsNilpotent b :=
      ⟨p, etaleFrobeniusMap_kernel_pow R p φ b hb⟩
    obtain ⟨s, hs⟩ := CartierSimpleAlgebra.lift_of_nil_kernel f g hf' q hsurj hker
      (AlgHom.id P A)
    exact hasEtaleFrobSquare_of_section R p φ s.toRingHom
      (fun a ↦ AlgHom.congr_fun hs a) (fun b ↦ s.commutes b)

/-- Localizing an algebra preserves its relative Frobenius square. -/
theorem hasEtaleFrobSquare_away (φ : P →ₐ[R] A) [HasEtaleFrobSquare R p φ] (a : A) :
    HasEtaleFrobSquare R p ((Algebra.algHom R A (Localization.Away a)).comp φ) := by
  let L := Localization.Away a
  let f : A →ₐ[R] L := Algebra.algHom R A L
  let ψ := f.comp φ
  let e := etaleFrobeniusEquiv R p φ
  let g : A →+* EtaleFrobTensor R p ψ :=
    (EtaleFrobTensor.map R p φ f).comp e.symm.toRingHom
  have hg (x : A) : etaleFrobeniusMap R p ψ (g x) = f x := by
    change etaleFrobeniusMap R p (f.comp φ)
      (EtaleFrobTensor.map R p φ f (e.symm x)) = f x
    rw [etaleFrobeniusMap_natural]
    exact congrArg f (e.apply_symm_apply x)
  have hgb (b : P) : g (φ b) = EtaleFrobTensor.includeRight R p ψ b := by
    have he : e.symm (φ b) = EtaleFrobTensor.includeRight R p φ b := by
      apply e.injective
      rw [e.apply_symm_apply]
      change φ b = relFrob R p A 1 * φ b
      rw [map_one, one_mul]
    change EtaleFrobTensor.map R p φ f (e.symm (φ b)) = _
    rw [he, EtaleFrobTensor.map_includeRight]
  have hu : IsUnit (g a) := by
    apply (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp
    rw [← etaleFrobeniusSource_map R p ψ, hg]
    exact (IsLocalization.Away.algebraMap_isUnit (S := L) a).map
      (etaleFrobeniusSource R p ψ)
  let s : L →+* EtaleFrobTensor R p ψ := IsLocalization.Away.lift a hu
  have hsg (x : A) : s (f x) = g x := IsLocalization.Away.lift_eq a hu x
  have hs : (etaleFrobeniusMap R p ψ).comp s = RingHom.id L := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    apply RingHom.ext
    intro x
    exact (congrArg (etaleFrobeniusMap R p ψ) (hsg x)).trans (hg x)
  exact hasEtaleFrobSquare_of_section R p ψ s (fun x ↦ RingHom.congr_fun hs x)
    (fun b ↦ (hsg (φ b)).trans (hgb b))

/-- The identity coordinate map has a Frobenius square; in particular this supplies
its polynomial-algebra constructor without a perfectness hypothesis. -/
instance hasEtaleFrobSquare_id : HasEtaleFrobSquare R p (AlgHom.id R P) where
  bijective := by
    let leftAction : Algebra (FrobTwist R p P) (FrobTwist R p P) :=
      (FrobTwist.map (p := p) (AlgHom.id R P)).toAlgebra
    let : Module (FrobTwist R p P) (FrobTwist R p P) := leftAction.toModule
    let rightAction : Algebra (FrobTwist R p P) P := (relFrob R p P).toAlgebra
    have : TensorProduct.CompatibleSMul (FrobTwist R p P) (FrobTwist R p P)
        (FrobTwist R p P) P :=
      ⟨fun a b c ↦ Quotient.sound' <| AddConGen.Rel.of _ _ <|
        TensorProduct.Eqv.of_smul a b c⟩
    let inv (b : P) : EtaleFrobTensor R p (AlgHom.id R P) :=
      EtaleFrobTensor.tmul R p (AlgHom.id R P) 1 b
    have hr (b : P) : etaleFrobeniusMap R p (AlgHom.id R P) (inv b) = b := by
      change relFrob R p P 1 * b = b
      rw [map_one, one_mul]
    have hl (x : EtaleFrobTensor R p (AlgHom.id R P)) :
        inv (etaleFrobeniusMap R p (AlgHom.id R P) x) = x := by
      refine @TensorProduct.inductionOn _ _ _ _ _ _ leftAction.toModule
        rightAction.toModule
        (fun z ↦ inv (etaleFrobeniusMap R p (AlgHom.id R P) z) = z) x ?_ ?_
      · intro a b
        change EtaleFrobTensor.tmul R p (AlgHom.id R P) 1 (relFrob R p P a * b) =
          EtaleFrobTensor.tmul R p (AlgHom.id R P) a b
        have hsc : FrobTwist.map (p := p) (AlgHom.id R P) a = a := by
          rw [FrobTwist.map_id, AlgHom.id_apply]
        change @TensorProduct.tmul _ _ _ _ _ _ leftAction.toModule rightAction.toModule
          1 (a • b) = _
        rw [← TensorProduct.smul_tmul]
        change EtaleFrobTensor.tmul R p (AlgHom.id R P)
          (FrobTwist.map (AlgHom.id R P) a * 1) b = _
        rw [hsc, mul_one]
      · intro x y hx hy
        change EtaleFrobTensor.tmul R p (AlgHom.id R P) 1
          (etaleFrobeniusMap R p (AlgHom.id R P) (x + y)) = x + y
        have hmap := (etaleFrobeniusMap R p (AlgHom.id R P)).map_add x y
        have hadd (u v : P) :
            EtaleFrobTensor.tmul R p (AlgHom.id R P) 1 (u + v) =
              EtaleFrobTensor.tmul R p (AlgHom.id R P) 1 u +
                EtaleFrobTensor.tmul R p (AlgHom.id R P) 1 v :=
          @TensorProduct.tmul_add _ _ _ _ _ _ leftAction.toModule rightAction.toModule 1 u v
        exact (congrArg (EtaleFrobTensor.tmul R p (AlgHom.id R P) 1) hmap).trans
          ((hadd _ _).trans (congrArg₂ (· + ·) hx hy))
    exact ⟨Function.LeftInverse.injective hl, Function.RightInverse.surjective hr⟩

/-- A Frobenius square makes the coordinate differentials generate all relative differentials. -/
lemma frobSquare_kaehler_span (φ : P →ₐ[R] A) [HasEtaleFrobSquare R p φ] :
    Submodule.span A (Set.range (fun b : P ↦ KaehlerDifferential.D R A (φ b))) = ⊤ := by
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation R A]
  apply Submodule.span_le.mpr
  rintro _ ⟨a, rfl⟩
  obtain ⟨x, rfl⟩ := (HasEtaleFrobSquare.bijective (R := R) (p := p) (φ := φ)).surjective a
  induction x using EtaleFrobTensor.induction_on with
  | pure c b =>
    rw [etaleFrobeniusMap_tmul, Derivation.leibniz, kaehlerD_relFrob, smul_zero, add_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  | add x y hx hy =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ hx hy

/-- Coordinate expression for a polynomial differential after any algebra map. -/
lemma polynomial_kaehlerD_map_eq_sum {B : Type u} [CommRing B] [Algebra R B]
    (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] B)
    (f : MvPolynomial (Fin n) R) :
    KaehlerDifferential.D R B (φ f) = ∑ i : Fin n,
      φ (MvPolynomial.pderiv i f) • KaehlerDifferential.D R B (φ (MvPolynomial.X i)) := by
  rw [← kaehlerMap_D φ f, polynomial_kaehlerD_eq_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [kaehlerMap_smul, kaehlerMap_D]

/-- Polynomial Frobenius coordinates generate the Kähler module. -/
lemma frobSquare_polynomial_kaehler_span {B : Type u} [CommRing B] [Algebra R B]
    (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] B)
    [HasEtaleFrobSquare R p φ] :
    Submodule.span B (Set.range (fun i : Fin n ↦ KaehlerDifferential.D R B (φ (MvPolynomial.X i)))) = ⊤ := by
  apply top_unique
  rw [← frobSquare_kaehler_span R p φ]
  apply Submodule.span_le.mpr
  rintro _ ⟨f, rfl⟩
  change KaehlerDifferential.D R B (φ f) ∈ _
  rw [polynomial_kaehlerD_map_eq_sum R n φ f]
  exact Submodule.sum_mem _ (fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))

variable (A)

/-- The relative Frobenius action on the original algebra. -/
local instance FrobTwist.relativeAlgebra : Algebra (FrobTwist R p A) A :=
  (relFrob R p A).toAlgebra

local instance FrobTwist.relativeScalarTower : IsScalarTower R (FrobTwist R p A) A :=
  IsScalarTower.of_algebraMap_eq fun r ↦ (AlgHom.commutes (relFrob R p A) r).symm

local instance kaehlerFrobScalarTower :
    IsScalarTower (FrobTwist R p A) A (KaehlerDifferential R A) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Relative differentials already kill the entire relative Frobenius base. -/
def kaehlerFrobBaseDerivation :
    Derivation (FrobTwist R p A) A (KaehlerDifferential R A) where
  toFun := KaehlerDifferential.D R A
  map_add' := map_add _
  map_smul' c a := by
    change KaehlerDifferential.D R A (relFrob R p A c * a) =
      relFrob R p A c • KaehlerDifferential.D R A a
    rw [Derivation.leibniz, kaehlerD_relFrob, smul_zero, add_zero]
  map_one_eq_zero' := Derivation.map_one_eq_zero _
  leibniz' := Derivation.leibniz (KaehlerDifferential.D R A)

/-- Enlarging the differential base by relative Frobenius changes no Kähler differentials. -/
def kaehlerFrobBaseEquiv :
    KaehlerDifferential R A ≃ₗ[A] KaehlerDifferential (FrobTwist R p A) A := by
  letI : IsScalarTower (FrobTwist R p A) A (KaehlerDifferential R A) :=
    kaehlerFrobScalarTower R p A
  refine { toLinearMap := KaehlerDifferential.map R (FrobTwist R p A) A A
           invFun := (kaehlerFrobBaseDerivation R p A).liftKaehlerDifferential
           left_inv := ?_, right_inv := ?_ }
  · intro ω
    have h : (kaehlerFrobBaseDerivation R p A).liftKaehlerDifferential.comp
        (KaehlerDifferential.map R (FrobTwist R p A) A A) = LinearMap.id := by
      apply Derivation.liftKaehlerDifferential_unique
      apply Derivation.ext
      intro a
      change (kaehlerFrobBaseDerivation R p A).liftKaehlerDifferential
        (KaehlerDifferential.map R (FrobTwist R p A) A A (KaehlerDifferential.D R A a)) =
          KaehlerDifferential.D R A a
      rw [KaehlerDifferential.map_D, Derivation.liftKaehlerDifferential_comp_D]
      rfl
    exact LinearMap.congr_fun h ω
  · intro ω
    have h : (KaehlerDifferential.map R (FrobTwist R p A) A A).comp
        (kaehlerFrobBaseDerivation R p A).liftKaehlerDifferential = LinearMap.id := by
      apply Derivation.liftKaehlerDifferential_unique
      apply Derivation.ext
      intro a
      change KaehlerDifferential.map R (FrobTwist R p A) A A
        ((kaehlerFrobBaseDerivation R p A).liftKaehlerDifferential
          (KaehlerDifferential.D (FrobTwist R p A) A a)) =
            KaehlerDifferential.D (FrobTwist R p A) A a
      rw [Derivation.liftKaehlerDifferential_comp_D]
      change KaehlerDifferential.map R (FrobTwist R p A) A A
        (KaehlerDifferential.D R A a) = KaehlerDifferential.D (FrobTwist R p A) A a
      simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
        KaehlerDifferential.map_D R (FrobTwist R p A) A A a
    exact LinearMap.congr_fun h ω

@[simp]
lemma kaehlerFrobBaseEquiv_D (a : A) :
    kaehlerFrobBaseEquiv R p A (KaehlerDifferential.D R A a) =
      KaehlerDifferential.D (FrobTwist R p A) A a := by
  exact KaehlerDifferential.map_D R (FrobTwist R p A) A A a

variable {A}

/-- The Frobenius square as an equivalence over its twisted factor. -/
def frobSquareTwistEquiv (φ : P →ₐ[R] A) [HasEtaleFrobSquare R p φ] :
    letI : Algebra (FrobTwist R p P) (FrobTwist R p A) := (FrobTwist.map φ).toAlgebra
    TensorProduct (FrobTwist R p P) (FrobTwist R p A) P ≃ₐ[FrobTwist R p A] A := by
  letI : Algebra (FrobTwist R p P) (FrobTwist R p A) := (FrobTwist.map φ).toAlgebra
  exact
    { __ := etaleFrobeniusEquiv R p φ
      commutes' c := by
        change relFrob R p A c * φ 1 = relFrob R p A c
        rw [map_one, mul_one] }

/-- The verified Frobenius square is a pushout of the two structural maps. -/
lemma frobSquare_isPushout (φ : P →ₐ[R] A) [HasEtaleFrobSquare R p φ] :
    letI : Algebra P A := φ.toAlgebra
    letI : Algebra (FrobTwist R p P) (FrobTwist R p A) := (FrobTwist.map φ).toAlgebra
    letI : Algebra (FrobTwist R p P) A := (φ.comp (relFrob R p P)).toAlgebra
    letI : IsScalarTower (FrobTwist R p P) P A :=
      IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    letI : IsScalarTower (FrobTwist R p P) (FrobTwist R p A) A :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (AlgHom.congr_fun (FrobTwist.relFrob_natural φ) c).symm
    Algebra.IsPushout (FrobTwist R p P) (FrobTwist R p A) P A := by
  let : Algebra P A := φ.toAlgebra
  let : Algebra (FrobTwist R p P) (FrobTwist R p A) := (FrobTwist.map φ).toAlgebra
  let : Algebra (FrobTwist R p P) A := (φ.comp (relFrob R p P)).toAlgebra
  let : IsScalarTower (FrobTwist R p P) P A :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsScalarTower (FrobTwist R p P) (FrobTwist R p A) A :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (AlgHom.congr_fun (FrobTwist.relFrob_natural φ) c).symm
  refine ⟨IsBaseChange.of_equiv (frobSquareTwistEquiv R p φ).toLinearEquiv ?_⟩
  intro b
  change relFrob R p A 1 * φ b = φ b
  rw [map_one, one_mul]

@[simp]
lemma kaehlerFrobBaseEquiv_symm_D (a : A) :
    (kaehlerFrobBaseEquiv R p A).symm (KaehlerDifferential.D (FrobTwist R p A) A a) =
      KaehlerDifferential.D R A a := by
  apply (kaehlerFrobBaseEquiv R p A).injective
  rw [LinearEquiv.apply_symm_apply, kaehlerFrobBaseEquiv_D]

/-- The Frobenius square transports the Kähler module without an additional étaleness hypothesis. -/
def etaleKaehlerEquiv (φ : P →ₐ[R] A) [HasEtaleFrobSquare R p φ] :
    letI : Algebra P A := φ.toAlgebra
    TensorProduct P A (KaehlerDifferential R P) ≃ₗ[A] KaehlerDifferential R A := by
  letI : Algebra P A := φ.toAlgebra
  letI : Algebra (FrobTwist R p P) (FrobTwist R p A) := (FrobTwist.map φ).toAlgebra
  letI : Algebra (FrobTwist R p P) A := (φ.comp (relFrob R p P)).toAlgebra
  letI : IsScalarTower (FrobTwist R p P) P A :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  letI : IsScalarTower (FrobTwist R p P) (FrobTwist R p A) A :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (AlgHom.congr_fun (FrobTwist.relFrob_natural φ) c).symm
  letI : Algebra.IsPushout (FrobTwist R p P) (FrobTwist R p A) P A :=
    frobSquare_isPushout R p φ
  exact ((kaehlerFrobBaseEquiv R p P).baseChange P A _ _).trans
    ((KaehlerDifferential.tensorKaehlerEquiv (FrobTwist R p P) (FrobTwist R p A) P A).trans
      (kaehlerFrobBaseEquiv R p A).symm)

@[simp]
lemma etaleKaehlerEquiv_tmul_D (φ : P →ₐ[R] A) [HasEtaleFrobSquare R p φ] (a : A) (b : P) :
    letI : Algebra P A := φ.toAlgebra
    etaleKaehlerEquiv R p φ (TensorProduct.tmul P a (KaehlerDifferential.D R P b)) =
      a • KaehlerDifferential.D R A (φ b) := by
  let : Algebra P A := φ.toAlgebra
  simp only [etaleKaehlerEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    kaehlerFrobBaseEquiv_D, KaehlerDifferential.tensorKaehlerEquiv_tmul_D,
    map_smul, kaehlerFrobBaseEquiv_symm_D]
  rfl

/-- The coordinate differentials form a basis under a polynomial Frobenius square. -/
def etaleKaehlerBasis {B : Type u} [CommRing B] [Algebra R B]
    (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] B) [HasEtaleFrobSquare R p φ] :
    Module.Basis (Fin n) B (KaehlerDifferential R B) := by
  letI : Algebra (MvPolynomial (Fin n) R) B := φ.toAlgebra
  exact (Algebra.TensorProduct.basis B (KaehlerDifferential.mvPolynomialBasis R (Fin n))).map
    (etaleKaehlerEquiv R p φ)

@[simp]
lemma etaleKaehlerBasis_apply {B : Type u} [CommRing B] [Algebra R B]
    (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] B) [HasEtaleFrobSquare R p φ] (i : Fin n) :
    etaleKaehlerBasis R p n φ i = KaehlerDifferential.D R B (φ (MvPolynomial.X i)) := by
  simp only [etaleKaehlerBasis, Module.Basis.map_apply, Algebra.TensorProduct.basis_apply,
    KaehlerDifferential.mvPolynomialBasis_apply, etaleKaehlerEquiv_tmul_D, one_smul]

/-- Ordered coordinate wedges give a basis in every form degree. -/
def etaleFormBasis {B : Type u} [CommRing B] [Algebra R B]
    (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] B) [HasEtaleFrobSquare R p φ] (r : ℕ) :
    Module.Basis (Set.powersetCard (Fin n) r) B (deRhamModule R B r) :=
  (etaleKaehlerBasis R p n φ).exteriorPower r

lemma etaleFormBasis_map {B : Type u} [CommRing B] [Algebra R B]
    (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] B) [HasEtaleFrobSquare R p φ]
    (r : ℕ) (S : Set.powersetCard (Fin n) r) :
    deRhamMap φ r (polyFormBasis R n r S) = etaleFormBasis R p n φ r S := by
  apply Subtype.ext
  rw [deRhamMap_coe, polyFormBasis_coe, deRhamAlgMap_ιMulti]
  simp only [etaleFormBasis, exteriorPower.basis_apply, exteriorPower.ιMulti_family_apply_coe,
    ExteriorAlgebra.ιMulti_family, Function.comp_def, etaleKaehlerBasis_apply, kaehlerMap_D]

/-- Base change of forms along the polynomial chart, expressed in coordinate-wedge bases. -/
def etaleFormBaseChange {B : Type u} [CommRing B] [Algebra R B]
    (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] B) [HasEtaleFrobSquare R p φ] (r : ℕ) :
    letI : Algebra (MvPolynomial (Fin n) R) B := φ.toAlgebra
    TensorProduct (MvPolynomial (Fin n) R) B (deRhamModule R (MvPolynomial (Fin n) R) r) ≃ₗ[B]
      deRhamModule R B r := by
  letI : Algebra (MvPolynomial (Fin n) R) B := φ.toAlgebra
  exact (Algebra.TensorProduct.basis B (polyFormBasis R n r)).repr.trans
    (etaleFormBasis R p n φ r).repr.symm

lemma etaleFormBaseChange_tmul_basis {B : Type u} [CommRing B] [Algebra R B]
    (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] B) [HasEtaleFrobSquare R p φ]
    (r : ℕ) (a : B) (S : Set.powersetCard (Fin n) r) :
    letI : Algebra (MvPolynomial (Fin n) R) B := φ.toAlgebra
    etaleFormBaseChange R p n φ r (TensorProduct.tmul (MvPolynomial (Fin n) R) a (polyFormBasis R n r S)) =
      a • etaleFormBasis R p n φ r S := by
  let : Algebra (MvPolynomial (Fin n) R) B := φ.toAlgebra
  rw [← Algebra.TensorProduct.basis_repr_symm_apply' (polyFormBasis R n r) a S, map_smul]
  apply congrArg (a • ·)
  change (etaleFormBasis R p n φ r).repr.symm
    ((Algebra.TensorProduct.basis B (polyFormBasis R n r)).repr
      (Algebra.TensorProduct.basis B (polyFormBasis R n r) S)) = _
  rw [Module.Basis.repr_self, Module.Basis.repr_symm_single, one_smul]

/-- Forms vanish above the number of Frobenius coordinates. -/
lemma etaleForm_eq_zero_of_lt {B : Type u} [CommRing B] [Algebra R B]
    (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] B) [HasEtaleFrobSquare R p φ]
    (r : ℕ) (hr : n < r) (ω : deRhamModule R B r) : ω = 0 := by
  apply (etaleFormBasis R p n φ r).repr.injective
  ext S
  have hc := Finset.card_le_card (Finset.subset_univ S.val)
  rw [S.property, Finset.card_univ, Fintype.card_fin] at hc
  omega

lemma etaleForm_top_closed {B : Type u} [CommRing B] [Algebra R B]
    (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] B) [HasEtaleFrobSquare R p φ]
    (ω : deRhamModule R B n) : deRhamDiff R B n ω = 0 :=
  etaleForm_eq_zero_of_lt R p n φ (n + 1) (Nat.lt_succ_self n) _

/-- Extend the Frobenius-linear polynomial form modules along the map of twists. -/
def etaleFormFrobBaseChange {B : Type u} [CommRing B] [Algebra R B]
    (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] B) [HasEtaleFrobSquare R p φ] (r : ℕ) :
    letI : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
      (FrobTwist.map φ).toAlgebra
    TensorProduct (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B)
      (deRhamModule R (MvPolynomial (Fin n) R) r) ≃ₗ[FrobTwist R p B] deRhamModule R B r := by
  classical
  letI : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
    (FrobTwist.map φ).toAlgebra
  let e : deRhamModule R (MvPolynomial (Fin n) R) r ≃ₗ[FrobTwist R p (MvPolynomial (Fin n) R)]
      (Set.powersetCard (Fin n) r →₀ MvPolynomial (Fin n) R) :=
    { __ := (polyFormBasis R n r).repr.toAddEquiv
      map_smul' c ω := by
        change (polyFormBasis R n r).repr (relFrob R p (MvPolynomial (Fin n) R) c • ω) =
          relFrob R p (MvPolynomial (Fin n) R) c • (polyFormBasis R n r).repr ω
        exact map_smul _ _ _ }
  let e' : (Set.powersetCard (Fin n) r →₀ B) ≃ₗ[FrobTwist R p B] deRhamModule R B r :=
    { __ := (etaleFormBasis R p n φ r).repr.symm.toAddEquiv
      map_smul' c ω := by
        change (etaleFormBasis R p n φ r).repr.symm (relFrob R p B c • ω) =
          relFrob R p B c • (etaleFormBasis R p n φ r).repr.symm ω
        exact map_smul _ _ _ }
  exact (e.baseChange
        (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) _ _).trans
    ((TensorProduct.finsuppRight (FrobTwist R p (MvPolynomial (Fin n) R))
      (FrobTwist R p B) (FrobTwist R p B) (MvPolynomial (Fin n) R)
      (Set.powersetCard (Fin n) r)).trans
      ((Finsupp.mapRange.linearEquiv (frobSquareTwistEquiv R p φ).toLinearEquiv).trans
        e'))

lemma etaleFormBasis_repr_map {B : Type u} [CommRing B] [Algebra R B]
    (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] B) [HasEtaleFrobSquare R p φ]
    (r : ℕ) (ω : deRhamModule R (MvPolynomial (Fin n) R) r)
    (S : Set.powersetCard (Fin n) r) :
    (etaleFormBasis R p n φ r).repr (deRhamMap φ r ω) S =
      φ ((polyFormBasis R n r).repr ω S) := by
  classical
  obtain ⟨x, rfl⟩ := (polyFormBasis R n r).repr.symm.surjective ω
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  | single T f =>
    rw [Module.Basis.repr_symm_single, deRhamMap_smul, etaleFormBasis_map,
      map_smul, Module.Basis.repr_self, map_smul, Module.Basis.repr_self]
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
    by_cases h : T = S
    · subst S; simp
    · simp [h]

/-- A pure tensor is the expected Frobenius scalar times the pulled-back form. -/
lemma etaleFormFrobBaseChange_tmul {B : Type u} [CommRing B] [Algebra R B]
    (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] B) [HasEtaleFrobSquare R p φ]
    (r : ℕ) (c : FrobTwist R p B) (ω : deRhamModule R (MvPolynomial (Fin n) R) r) :
    letI : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
      (FrobTwist.map φ).toAlgebra
    etaleFormFrobBaseChange R p n φ r
      (TensorProduct.tmul (FrobTwist R p (MvPolynomial (Fin n) R)) c ω) =
        c • deRhamMap φ r ω := by
  let : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
    (FrobTwist.map φ).toAlgebra
  apply (etaleFormBasis R p n φ r).repr.injective
  ext S
  change (etaleFormBasis R p n φ r).repr
      ((etaleFormBasis R p n φ r).repr.symm _) S =
    (etaleFormBasis R p n φ r).repr (relFrob R p B c • deRhamMap φ r ω) S
  rw [LinearEquiv.apply_symm_apply, map_smul]
  simp only [LinearEquiv.coe_coe, Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_apply,
    LinearEquiv.baseChange_tmul,
    TensorProduct.finsuppRight_apply_tmul_apply, Finsupp.smul_apply, smul_eq_mul,
    etaleFormBasis_repr_map]
  rfl

/-- Differentials of the twisted chart generate the Kähler module on the twist. -/
lemma frobSquare_twist_kaehler_span (φ : P →ₐ[R] A) [HasEtaleFrobSquare R p φ] :
    Submodule.span (FrobTwist R p A)
      (Set.range (fun x : FrobTwist R p P ↦ KaehlerDifferential.D R (FrobTwist R p A)
        (FrobTwist.map φ x))) = ⊤ := by
  let N := Submodule.span (FrobTwist R p A)
    (Set.range (fun x : FrobTwist R p P ↦ KaehlerDifferential.D R (FrobTwist R p A)
      (FrobTwist.map φ x)))
  have hl (a : A) : KaehlerDifferential.D R (FrobTwist R p A)
      (FrobTwist.includeLeft R p A a) ∈ N := by
    obtain ⟨x, rfl⟩ := (HasEtaleFrobSquare.bijective (R := R) (p := p) (φ := φ)).surjective a
    induction x using EtaleFrobTensor.induction_on with
    | pure c b =>
      rw [etaleFrobeniusMap_tmul, map_mul, FrobTwist.includeLeft_relFrob,
        Derivation.leibniz, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul (FrobTwist R p A),
        algebra_prime_eq_zero R p (FrobTwist R p A), zero_smul, smul_zero, add_zero]
      apply Submodule.smul_mem
      exact Submodule.subset_span ⟨FrobTwist.includeLeft R p P b, rfl⟩
    | add x y hx hy =>
      rw [map_add, map_add, map_add]
      exact Submodule.add_mem N hx hy
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation R (FrobTwist R p A)]
  apply Submodule.span_le.mpr
  rintro _ ⟨x, rfl⟩
  induction x using FrobTwist.induction_on with
  | pure a r =>
    rw [FrobTwist.tmul_eq_smul, Derivation.map_smul]
    exact Submodule.smul_of_tower_mem N r (hl a)
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem N hx hy

section EtaleCartier

variable {B : Type u} [CommRing B] [Algebra R B]
variable (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] B) [hφ : HasEtaleFrobSquare R p φ]

/-- The base change of polynomial forms on the twist. -/
abbrev etaleCartierSource (r : ℕ) : Type u :=
  letI : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
    (FrobTwist.map φ).toAlgebra
  TensorProduct (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B)
    (deRhamModule R (FrobTwist R p (MvPolynomial (Fin n) R)) r)

instance (r : ℕ) : AddCommGroup (etaleCartierSource R p n φ r) := by
  unfold etaleCartierSource
  infer_instance

instance (r : ℕ) : Module (FrobTwist R p B) (etaleCartierSource R p n φ r) := by
  unfold etaleCartierSource
  infer_instance

/-- The base change of the polynomial de Rham complex in degree `r`. -/
abbrev etaleFrobForms (r : ℕ) : Type u :=
  letI : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
    (FrobTwist.map φ).toAlgebra
  TensorProduct (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B)
    (deRhamModule R (MvPolynomial (Fin n) R) r)

/-- Polynomial inverse representatives transported through the Frobenius square. -/
def etaleCartierRep (r : ℕ) :
    etaleCartierSource R p n φ r →ₗ[FrobTwist R p B] deRhamModule R B r := by
  letI : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
    (FrobTwist.map φ).toAlgebra
  exact (etaleFormFrobBaseChange R p n φ r).toLinearMap.comp
    ((polyInvCartierRepFrob R p n r).baseChange (FrobTwist R p B))

/-- Coefficient extraction on the transported polynomial complex. -/
def etaleCartierCoefficients (r : ℕ) :
    deRhamModule R B r →ₗ[FrobTwist R p B] etaleCartierSource R p n φ r := by
  letI : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
    (FrobTwist.map φ).toAlgebra
  exact ((polyCartierFrob R p n r).baseChange (FrobTwist R p B)).comp
    (etaleFormFrobBaseChange R p n φ r).symm.toLinearMap

/-- The transported contraction from degree `r + 1` to degree `r`. -/
def etaleCartierHomotopy (r : ℕ) :
    deRhamModule R B (r + 1) →ₗ[FrobTwist R p B] deRhamModule R B r := by
  letI : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
    (FrobTwist.map φ).toAlgebra
  exact (etaleFormFrobBaseChange R p n φ r).toLinearMap.comp
    (((polyCartierFrobHomotopy R p n r).baseChange (FrobTwist R p B)).comp
      (etaleFormFrobBaseChange R p n φ (r + 1)).symm.toLinearMap)

lemma etaleFormFrobBaseChange_diff (r : ℕ)
    (x : etaleFrobForms R p n φ r) :
    letI : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
      (FrobTwist.map φ).toAlgebra
    deRhamFrobDiff R p B r (etaleFormFrobBaseChange R p n φ r x) =
      etaleFormFrobBaseChange R p n φ (r + 1)
        (((deRhamFrobDiff R p (MvPolynomial (Fin n) R) r).baseChange (FrobTwist R p B)) x) := by
  let : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
    (FrobTwist.map φ).toAlgebra
  induction x using TensorProduct.inductionOn with
  | tmul c ω =>
    rw [etaleFormFrobBaseChange_tmul, map_smul, LinearMap.baseChange_tmul,
      etaleFormFrobBaseChange_tmul]
    exact congrArg (c • ·) (deRhamMap_diff φ r ω).symm
  | add x y hx hy => simp only [map_add, hx, hy]

@[simp]
lemma etaleCartierCoefficients_baseChange (r : ℕ)
    (x : etaleFrobForms R p n φ r) :
    letI : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
      (FrobTwist.map φ).toAlgebra
    etaleCartierCoefficients R p n φ r (etaleFormFrobBaseChange R p n φ r x) =
      ((polyCartierFrob R p n r).baseChange (FrobTwist R p B)) x := by
  let : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
    (FrobTwist.map φ).toAlgebra
  simp only [etaleCartierCoefficients, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

@[simp]
lemma etaleCartierHomotopy_baseChange (r : ℕ)
    (x : etaleFrobForms R p n φ (r + 1)) :
    letI : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
      (FrobTwist.map φ).toAlgebra
    etaleCartierHomotopy R p n φ r (etaleFormFrobBaseChange R p n φ (r + 1) x) =
      etaleFormFrobBaseChange R p n φ r
        (((polyCartierFrobHomotopy R p n r).baseChange (FrobTwist R p B)) x) := by
  let : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
    (FrobTwist.map φ).toAlgebra
  simp only [etaleCartierHomotopy, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

lemma etaleCartierCoefficients_rep (r : ℕ) (x : etaleCartierSource R p n φ r) :
    etaleCartierCoefficients R p n φ r (etaleCartierRep R p n φ r x) = x := by
  let : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
    (FrobTwist.map φ).toAlgebra
  change etaleCartierCoefficients R p n φ r (etaleFormFrobBaseChange R p n φ r _) = _
  rw [etaleCartierCoefficients_baseChange]
  induction x using TensorProduct.inductionOn with
  | tmul c ω => simp only [LinearMap.baseChange_tmul, polyCartierFrob_inv]
  | add x y hx hy => simp only [map_add, hx, hy]

lemma etaleCartierRep_closed (r : ℕ) (x : etaleCartierSource R p n φ r) :
    deRhamFrobDiff R p B r (etaleCartierRep R p n φ r x) = 0 := by
  let : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
    (FrobTwist.map φ).toAlgebra
  change deRhamFrobDiff R p B r (etaleFormFrobBaseChange R p n φ r _) = _
  rw [etaleFormFrobBaseChange_diff]
  induction x using TensorProduct.inductionOn with
  | tmul c ω =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, polyInvCartierRepFrob_closed,
      TensorProduct.tmul_zero, map_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

lemma etaleCartierCoefficients_diff (r : ℕ) (ω : deRhamModule R B r) :
    etaleCartierCoefficients R p n φ (r + 1) (deRhamFrobDiff R p B r ω) = 0 := by
  let : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
    (FrobTwist.map φ).toAlgebra
  obtain ⟨x, rfl⟩ := (etaleFormFrobBaseChange R p n φ r).surjective ω
  rw [etaleFormFrobBaseChange_diff, etaleCartierCoefficients_baseChange]
  induction x using TensorProduct.inductionOn with
  | tmul c ω =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, polyCartierFrob_diff,
      TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

lemma etaleCartierHomotopy_succ_identity (r : ℕ) (ω : deRhamModule R B (r + 1)) :
    deRhamFrobDiff R p B r (etaleCartierHomotopy R p n φ r ω) +
      etaleCartierHomotopy R p n φ (r + 1) (deRhamFrobDiff R p B (r + 1) ω) =
        ω - etaleCartierRep R p n φ (r + 1) (etaleCartierCoefficients R p n φ (r + 1) ω) := by
  let : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
    (FrobTwist.map φ).toAlgebra
  obtain ⟨x, rfl⟩ := (etaleFormFrobBaseChange R p n φ (r + 1)).surjective ω
  rw [etaleCartierHomotopy_baseChange, etaleFormFrobBaseChange_diff,
    etaleFormFrobBaseChange_diff, etaleCartierHomotopy_baseChange,
    etaleCartierCoefficients_baseChange]
  change (etaleFormFrobBaseChange R p n φ (r + 1)) _ +
      (etaleFormFrobBaseChange R p n φ (r + 1)) _ =
    (etaleFormFrobBaseChange R p n φ (r + 1)) x -
      (etaleFormFrobBaseChange R p n φ (r + 1)) _
  rw [← map_add, ← map_sub]
  apply congrArg (etaleFormFrobBaseChange R p n φ (r + 1))
  induction x using TensorProduct.inductionOn with
  | tmul c ω =>
    simp only [LinearMap.baseChange_tmul]
    rw [← TensorProduct.tmul_add, ← TensorProduct.tmul_sub]
    apply congrArg (TensorProduct.tmul (FrobTwist R p (MvPolynomial (Fin n) R)) c)
    change deRhamDiff R (MvPolynomial (Fin n) R) r (polyCartierHomotopy R p n r ω) +
      polyCartierHomotopy R p n (r + 1) (deRhamDiff R (MvPolynomial (Fin n) R) (r + 1) ω) =
        ω - polyInvCartierRepFrob R p n (r + 1)
          (polynomialTwistFormEquiv R p n (r + 1) (polyCartier R p n (r + 1) ω))
    rw [polyInvCartierRepFrob_twist]
    exact polyCartierHomotopy_succ_identity R p n r ω
  | add x y hx hy =>
    simp only [map_add]
    rw [add_add_add_comm, hx, hy]
    abel

lemma etaleCartierHomotopy_zero_identity (ω : deRhamModule R B 0) :
    etaleCartierHomotopy R p n φ 0 (deRhamFrobDiff R p B 0 ω) =
      ω - etaleCartierRep R p n φ 0 (etaleCartierCoefficients R p n φ 0 ω) := by
  let : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
    (FrobTwist.map φ).toAlgebra
  obtain ⟨x, rfl⟩ := (etaleFormFrobBaseChange R p n φ 0).surjective ω
  rw [etaleFormFrobBaseChange_diff, etaleCartierHomotopy_baseChange,
    etaleCartierCoefficients_baseChange]
  change (etaleFormFrobBaseChange R p n φ 0) _ =
    (etaleFormFrobBaseChange R p n φ 0) x - (etaleFormFrobBaseChange R p n φ 0) _
  have he := (etaleFormFrobBaseChange R p n φ 0).toLinearMap.map_sub x
    (((polyInvCartierRepFrob R p n 0).baseChange (FrobTwist R p B))
      (((polyCartierFrob R p n 0).baseChange (FrobTwist R p B)) x))
  simp only [LinearEquiv.coe_coe] at he
  rw [← he]
  clear he
  apply congrArg (etaleFormFrobBaseChange R p n φ 0)
  induction x using TensorProduct.inductionOn with
  | tmul c ω =>
    simp only [LinearMap.baseChange_tmul]
    rw [← TensorProduct.tmul_sub]
    apply congrArg (TensorProduct.tmul (FrobTwist R p (MvPolynomial (Fin n) R)) c)
    change polyCartierHomotopy R p n 0 (deRhamDiff R (MvPolynomial (Fin n) R) 0 ω) =
      ω - polyInvCartierRepFrob R p n 0
        (polynomialTwistFormEquiv R p n 0 (polyCartier R p n 0 ω))
    rw [polyInvCartierRepFrob_twist]
    exact polyCartierHomotopy_zero_identity R p n ω
  | add x y hx hy => simp only [map_add, hx, hy]; abel

/-- The transported homotopy gives a specified primitive in positive top degree. -/
lemma etaleCartierCoefficients_top_exact (m : ℕ) (hn : n = m + 1)
    (ω : deRhamModule R B (m + 1)) (hω : etaleCartierCoefficients R p n φ (m + 1) ω = 0) :
    deRhamDiff R B m (etaleCartierHomotopy R p n φ m ω) = ω := by
  let : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
    (FrobTwist.map φ).toAlgebra
  have hc : deRhamFrobDiff R p B (m + 1) ω = 0 := by
    subst n
    exact etaleForm_top_closed R p (m + 1) φ ω
  have h := etaleCartierHomotopy_succ_identity R p n φ m ω
  rw [hc, hω, map_zero, map_zero, add_zero, sub_zero] at h
  exact h

/-- Transported inverse representatives as cohomology classes. -/
def etaleCartierRepClass (r : ℕ) :
    etaleCartierSource R p n φ r →ₗ[FrobTwist R p B] H_dR_local (p := p) R B r :=
  ((deRhamFrobComplex R p B).boundariesInCycles (Int.ofNat r)).mkQ.comp
    ((etaleCartierRep R p n φ r).codRestrict
      ((deRhamFrobComplex R p B).cycles (Int.ofNat r))
      (etaleCartierRep_closed R p n φ r))

lemma etaleCartierCoefficients_of_boundary (r : ℕ) (ω : deRhamModule R B r)
    (hω : ω ∈ (deRhamFrobComplex R p B).boundaries (Int.ofNat r)) :
    etaleCartierCoefficients R p n φ r ω = 0 := by
  cases r with
  | zero =>
    obtain ⟨η, hη⟩ := hω
    have hη0 : η = 0 := Subsingleton.elim (α := PUnit) _ _
    rw [hη0, map_zero] at hη
    change (0 : deRhamModule R B 0) = ω at hη
    rw [← hη, map_zero]
  | succ r =>
    obtain ⟨η, hη⟩ := ((deRhamFrobComplex R p B).mem_boundaries_succ_iff
      (Int.ofNat r) ω).mp hω
    change deRhamFrobDiff R p B r η = ω at hη
    rw [← hη]
    exact etaleCartierCoefficients_diff R p n φ r η

/-- Transported coefficient extraction descends through all exact forms. -/
def etaleCartierCoefficientsOnH (r : ℕ) :
    H_dR_local (p := p) R B r →ₗ[FrobTwist R p B] etaleCartierSource R p n φ r :=
  ((deRhamFrobComplex R p B).boundariesInCycles (Int.ofNat r)).liftQ
    ((etaleCartierCoefficients R p n φ r).comp
      ((deRhamFrobComplex R p B).cycles (Int.ofNat r)).subtype)
    (fun ω hω ↦ etaleCartierCoefficients_of_boundary R p n φ r ω.val hω)

@[simp]
lemma etaleCartierCoefficientsOnH_mkH (r : ℕ) (ω : deRhamModule R B r)
    (hω : deRhamDiff R B r ω = 0) :
    etaleCartierCoefficientsOnH R p n φ r
      ((deRhamFrobComplex R p B).mkH (Int.ofNat r) ω hω) =
        etaleCartierCoefficients R p n φ r ω := rfl

lemma etaleCartier_class_identity (r : ℕ) (ω : deRhamModule R B r)
    (hω : deRhamDiff R B r ω = 0) :
    (deRhamFrobComplex R p B).mkH (Int.ofNat r) ω hω =
      etaleCartierRepClass R p n φ r (etaleCartierCoefficients R p n φ r ω) := by
  cases r with
  | zero =>
    have h := etaleCartierHomotopy_zero_identity R p n φ ω
    change etaleCartierHomotopy R p n φ 0 (deRhamDiff R B 0 ω) = _ at h
    rw [hω, map_zero] at h
    have he := sub_eq_zero.mp h.symm
    apply congrArg Submodule.Quotient.mk
    exact Subtype.ext he
  | succ r =>
    apply ((deRhamFrobComplex R p B).mkH_eq_mkH_iff (Int.ofNat (r + 1)) _ _ _ _).mpr
    apply ((deRhamFrobComplex R p B).mem_boundaries_succ_iff (Int.ofNat r) _).mpr
    refine ⟨etaleCartierHomotopy R p n φ r ω, ?_⟩
    have h := etaleCartierHomotopy_succ_identity R p n φ r ω
    change deRhamDiff R B r (etaleCartierHomotopy R p n φ r ω) +
      etaleCartierHomotopy R p n φ (r + 1) (deRhamDiff R B (r + 1) ω) = _ at h
    rw [hω, map_zero, add_zero] at h
    exact h

/-- The split polynomial contraction remains a cohomology equivalence after the Frobenius square. -/
def etaleCartierCoordinateEquiv (r : ℕ) :
    etaleCartierSource R p n φ r ≃ₗ[FrobTwist R p B] H_dR_local (p := p) R B r where
  __ := etaleCartierRepClass R p n φ r
  invFun := etaleCartierCoefficientsOnH R p n φ r
  left_inv x := etaleCartierCoefficients_rep R p n φ r x
  right_inv x := by
    induction x using Submodule.Quotient.induction_on with
    | H ω => exact (etaleCartier_class_identity R p n φ r ω.val ω.property).symm

/-- The natural map from base-changed twisted polynomial forms to forms on the twist. -/
def etaleCartierSourceMap (r : ℕ) :
    etaleCartierSource R p n φ r →ₗ[FrobTwist R p B] deRhamModule R (FrobTwist R p B) r := by
  letI : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
    (FrobTwist.map φ).toAlgebra
  letI : IsScalarTower (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B)
      (deRhamModule R (FrobTwist R p B) r) :=
    IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let f : deRhamModule R (FrobTwist R p (MvPolynomial (Fin n) R)) r →ₗ[
      FrobTwist R p (MvPolynomial (Fin n) R)] deRhamModule R (FrobTwist R p B) r :=
    { toFun := deRhamMap (FrobTwist.map φ) r
      map_add' := map_add _
      map_smul' c ω := deRhamMap_smul (FrobTwist.map φ) r c ω }
  exact f.liftBaseChange (FrobTwist R p B)

omit hφ in
lemma etaleCartierSourceMap_tmul (r : ℕ) (c : FrobTwist R p B)
    (ω : deRhamModule R (FrobTwist R p (MvPolynomial (Fin n) R)) r) :
    letI : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
      (FrobTwist.map φ).toAlgebra
    etaleCartierSourceMap R p n φ r
      (TensorProduct.tmul (FrobTwist R p (MvPolynomial (Fin n) R)) c ω) =
        c • deRhamMap (FrobTwist.map φ) r ω := rfl

lemma etaleCartierSourceMap_surjective (r : ℕ) :
    Function.Surjective (etaleCartierSourceMap R p n φ r) := by
  let : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
    (FrobTwist.map φ).toAlgebra
  have hs : Submodule.span (FrobTwist R p B)
      (Set.range (kaehlerMap (FrobTwist.map φ))) = ⊤ := by
    apply top_unique
    rw [← frobSquare_twist_kaehler_span R p φ]
    apply Submodule.span_mono
    rintro _ ⟨x, rfl⟩
    exact ⟨KaehlerDifferential.D R _ x, kaehlerMap_D (FrobTwist.map φ) x⟩
  rw [← LinearMap.range_eq_top]
  apply top_unique
  rw [← exteriorPower.ιMulti_span_of_span (FrobTwist R p B) r _ hs]
  apply Submodule.span_le.mpr
  rintro _ ⟨v, hv, rfl⟩
  have hv' (i : Fin r) : ∃ η, kaehlerMap (FrobTwist.map φ) η = v i :=
    hv (Set.mem_range_self i)
  choose w hw using hv'
  refine ⟨TensorProduct.tmul (FrobTwist R p (MvPolynomial (Fin n) R)) 1
    (exteriorPower.ιMulti (FrobTwist R p (MvPolynomial (Fin n) R)) r w), ?_⟩
  rw [etaleCartierSourceMap_tmul, one_smul, deRhamMap_ιMulti]
  exact congrArg (exteriorPower.ιMulti (FrobTwist R p B) r) (funext hw)

lemma invCartier_etaleCartierSourceMap (r : ℕ) (x : etaleCartierSource R p n φ r) :
    invCartier R p B r (etaleCartierSourceMap R p n φ r x) =
      etaleCartierRepClass R p n φ r x := by
  let : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
    (FrobTwist.map φ).toAlgebra
  induction x using TensorProduct.inductionOn with
  | tmul c ω =>
    have ht : TensorProduct.tmul (FrobTwist R p (MvPolynomial (Fin n) R)) c ω =
        c • TensorProduct.tmul (FrobTwist R p (MvPolynomial (Fin n) R)) 1 ω := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [ht, map_smul, map_smul, map_smul]
    apply congrArg (c • ·)
    obtain ⟨η, rfl⟩ := (polynomialTwistFormEquiv R p n r).surjective ω
    rw [etaleCartierSourceMap_tmul, one_smul, ← invCartier_natural, invCartier_polynomial]
    change H_dR_local.map R p (MvPolynomial (Fin n) R) φ r
      ((deRhamFrobComplex R p (MvPolynomial (Fin n) R)).mkH (Int.ofNat r)
        (polyInvCartierRepresentative R p n r η) _) =
      (deRhamFrobComplex R p B).mkH (Int.ofNat r) _ _
    rw [H_dR_local.map_mkH]
    unfold KComplex.mkH
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    change deRhamMap φ r (polyInvCartierRepresentative R p n r η) =
      etaleFormFrobBaseChange R p n φ r
        (((polyInvCartierRepFrob R p n r).baseChange (FrobTwist R p B))
          (TensorProduct.tmul (FrobTwist R p (MvPolynomial (Fin n) R)) 1
            (polynomialTwistFormEquiv R p n r η)))
    rw [LinearMap.baseChange_tmul, polyInvCartierRepFrob_twist, etaleFormFrobBaseChange_tmul]
    exact (one_smul (FrobTwist R p B) _).symm
  | add x y hx hy => simp only [map_add, hx, hy]

include hφ in
/-- Intrinsic inverse Cartier is bijective for every polynomial Frobenius square. -/
theorem invCartier_bijective_of_frobSquare (r : ℕ) :
    Function.Bijective (invCartier R p B r) := by
  constructor
  · intro ω η h
    obtain ⟨x, rfl⟩ := etaleCartierSourceMap_surjective R p n φ r ω
    obtain ⟨y, rfl⟩ := etaleCartierSourceMap_surjective R p n φ r η
    rw [invCartier_etaleCartierSourceMap, invCartier_etaleCartierSourceMap] at h
    exact congrArg (etaleCartierSourceMap R p n φ r)
      ((etaleCartierCoordinateEquiv R p n φ r).injective h)
  · intro z
    obtain ⟨x, hx⟩ := (etaleCartierCoordinateEquiv R p n φ r).surjective z
    exact ⟨etaleCartierSourceMap R p n φ r x,
      (invCartier_etaleCartierSourceMap R p n φ r x).trans hx⟩

/-- Cartier over a polynomial Frobenius square, with intrinsic inverse Cartier as its forward map. -/
def etaleCartierEquiv (r : ℕ) :
    deRhamModule R (FrobTwist R p B) r ≃ₗ[FrobTwist R p B] H_dR_local (p := p) R B r :=
  LinearEquiv.ofBijective (invCartier R p B r) (invCartier_bijective_of_frobSquare R p n φ r)

@[simp]
lemma etaleCartierEquiv_apply (r : ℕ) (ω : deRhamModule R (FrobTwist R p B) r) :
    etaleCartierEquiv R p n φ r ω = invCartier R p B r ω := rfl

/-- Cartier on closed forms, before quotienting the target by any differential. -/
def etaleCartier (r : ℕ) :
    (deRhamFrobComplex R p B).cycles (Int.ofNat r) →ₗ[FrobTwist R p B]
      deRhamModule R (FrobTwist R p B) r :=
  (etaleCartierEquiv R p n φ r).symm.toLinearMap.comp
    ((deRhamFrobComplex R p B).boundariesInCycles (Int.ofNat r)).mkQ

lemma etaleCartier_eq_coefficients (r : ℕ)
    (ω : (deRhamFrobComplex R p B).cycles (Int.ofNat r)) :
    etaleCartier R p n φ r ω =
      etaleCartierSourceMap R p n φ r (etaleCartierCoefficients R p n φ r ω.val) := by
  apply (etaleCartierEquiv R p n φ r).injective
  change etaleCartierEquiv R p n φ r ((etaleCartierEquiv R p n φ r).symm
    ((deRhamFrobComplex R p B).mkH (Int.ofNat r) ω.val ω.property)) = _
  rw [LinearEquiv.apply_symm_apply, etaleCartierEquiv_apply, invCartier_etaleCartierSourceMap]
  exact etaleCartier_class_identity R p n φ r ω.val ω.property

lemma etaleCartierSourceMap_injective (r : ℕ) :
    Function.Injective (etaleCartierSourceMap R p n φ r) := by
  intro x y h
  apply (etaleCartierCoordinateEquiv R p n φ r).injective
  change etaleCartierRepClass R p n φ r x = etaleCartierRepClass R p n φ r y
  rw [← invCartier_etaleCartierSourceMap, ← invCartier_etaleCartierSourceMap, h]

/-- The transported contraction is a primitive for every top form killed by Cartier. -/
theorem etaleCartier_top_exact (m : ℕ) (hn : n = m + 1)
    (ω : (deRhamFrobComplex R p B).cycles (Int.ofNat (m + 1)))
    (hω : etaleCartier R p n φ (m + 1) ω = 0) :
    ∃ ξ : deRhamModule R B m, deRhamDiff R B m ξ = ω.val := by
  refine ⟨etaleCartierHomotopy R p n φ m ω.val, ?_⟩
  apply etaleCartierCoefficients_top_exact R p n φ m hn ω.val
  apply etaleCartierSourceMap_injective R p n φ (m + 1)
  rw [map_zero, ← etaleCartier_eq_coefficients, hω]

/-- The intrinsic inverse relation characterizes Cartier on a closed representative. -/
lemma invCartier_etaleCartier (r : ℕ)
    (ω : (deRhamFrobComplex R p B).cycles (Int.ofNat r)) :
    invCartier R p B r (etaleCartier R p n φ r ω) =
      (deRhamFrobComplex R p B).mkH (Int.ofNat r) ω.val ω.property :=
  (etaleCartierEquiv R p n φ r).apply_symm_apply _

/-- Cartier commutes with every base-algebra map between polynomial Frobenius squares. -/
theorem etaleCartier_natural {D : Type u} [CommRing D] [Algebra R D]
    (k : ℕ) (ψ : MvPolynomial (Fin k) R →ₐ[R] D) [HasEtaleFrobSquare R p ψ]
    (f : B →ₐ[R] D) (r : ℕ)
    (ω : (deRhamFrobComplex R p B).cycles (Int.ofNat r)) :
    etaleCartier R p k ψ r ⟨deRhamMap f r ω.val, by
      exact (deRhamMap_diff f r ω.val).symm.trans
        ((congrArg (deRhamMap f (r + 1)) ω.property).trans (map_zero _))⟩ =
      deRhamMap (FrobTwist.map f) r (etaleCartier R p n φ r ω) := by
  apply (invCartier_bijective_of_frobSquare R p k ψ r).injective
  rw [invCartier_etaleCartier, ← invCartier_natural, invCartier_etaleCartier]
  rfl

/-- The coordinate extraction extends linearly to all forms for a chosen Frobenius chart. -/
def etaleCartierCoordinateMap (r : ℕ) :
    deRhamModule R B r →ₗ[FrobTwist R p B] deRhamModule R (FrobTwist R p B) r :=
  (etaleCartierSourceMap R p n φ r).comp (etaleCartierCoefficients R p n φ r)

lemma etaleCartierCoordinateMap_pullback (r : ℕ) (c : FrobTwist R p B)
    (ω : deRhamModule R (MvPolynomial (Fin n) R) r) :
    etaleCartierCoordinateMap R p n φ r (c • deRhamMap φ r ω) =
      c • deRhamMap (FrobTwist.map φ) r (polyCartierFrob R p n r ω) := by
  let : Algebra (FrobTwist R p (MvPolynomial (Fin n) R)) (FrobTwist R p B) :=
    (FrobTwist.map φ).toAlgebra
  rw [← etaleFormFrobBaseChange_tmul]
  change etaleCartierSourceMap R p n φ r
    (etaleCartierCoefficients R p n φ r (etaleFormFrobBaseChange R p n φ r _)) = _
  rw [etaleCartierCoefficients_baseChange, LinearMap.baseChange_tmul, etaleCartierSourceMap_tmul]

end EtaleCartier

/-- A residue vector as a finitely supported polynomial exponent. -/
def cartierResidueExponent {n : ℕ} (α : Fin n → Fin p) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i ↦ (α i).val)

/-- The residue vector selected by Cartier on the coordinate wedge `S`. -/
def cartierResidueDigit {n : ℕ} (S : Finset (Fin n)) : Fin n → Fin p :=
  fun i ↦ ⟨if i ∈ S then p - 1 else 0, by
    split_ifs
    · exact Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos
    · exact (Fact.out : p.Prime).pos⟩

omit [CharP R p] in
lemma polyCartier_residue_monomial {n r : ℕ} (S : Set.powersetCard (Fin n) r)
    (α : Fin n → Fin p) :
    polyCartier R p n r
      (MvPolynomial.monomial (cartierResidueExponent p α) (1 : R) • polyFormBasis R n r S) =
        if α = cartierResidueDigit p S.val then polyFormBasis R n r S else 0 := by
  classical
  have hq : polyCartierQuotient p (cartierResidueExponent p α) = 0 := by
    ext i
    exact Nat.div_eq_of_lt (α i).isLt
  have hd : polyCartierDigits p S.val (cartierResidueExponent p α) ↔
      α = cartierResidueDigit p S.val := by
    constructor
    · intro h
      funext i
      apply Fin.ext
      have hi := h i
      change (α i).val % p = _ at hi
      rwa [Nat.mod_eq_of_lt (α i).isLt] at hi
    · intro h i
      subst α
      change (cartierResidueDigit p S.val i).val % p = _
      rw [Nat.mod_eq_of_lt (cartierResidueDigit p S.val i).isLt]
      rfl
  change polyFormMap R n r _ _ = _
  rw [polyFormMap_smul_basis, polyCoefficientCartier_monomial, hq]
  simp only [hd]
  split_ifs
  · change (1 : MvPolynomial (Fin n) R) • polyFormBasis R n r S = _
    exact one_smul _ _
  · exact zero_smul _ _

/-- In a `p`-basis expansion Cartier selects precisely the residue vector belonging to each wedge. -/
theorem etaleCartier_coordinate_formula {B : Type u} [CommRing B] [Algebra R B]
    (n : ℕ) (φ : MvPolynomial (Fin n) R →ₐ[R] B) [HasEtaleFrobSquare R p φ]
    (r : ℕ) (c : Set.powersetCard (Fin n) r → (Fin n → Fin p) → FrobTwist R p B)
    (ω : (deRhamFrobComplex R p B).cycles (Int.ofNat r))
    (hω : ω.val = ∑ S : Set.powersetCard (Fin n) r, ∑ α : Fin n → Fin p,
      c S α • deRhamMap φ r
        (MvPolynomial.monomial (cartierResidueExponent p α) (1 : R) • polyFormBasis R n r S)) :
    etaleCartier R p n φ r ω = ∑ S : Set.powersetCard (Fin n) r,
      c S (cartierResidueDigit p S.val) • deRhamMap (FrobTwist.map φ) r
        (polynomialTwistFormEquiv R p n r (polyFormBasis R n r S)) := by
  classical
  rw [etaleCartier_eq_coefficients]
  change etaleCartierCoordinateMap R p n φ r ω.val = _
  rw [hω, map_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [map_sum]
  simp only [etaleCartierCoordinateMap_pullback, polyCartierFrob, LinearMap.coe_mk, AddHom.coe_mk,
    polyCartier_residue_monomial, apply_ite, map_zero, smul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end FrobeniusSquare

end HodgeComputer.CechDeRham
