import Proposal.GeometricIncidenceCartierFaces
import Proposal.GeometricContractionAlongMorphism
import Proposal.GeometricCurveNormalContraction
import Proposal.GeometricCurveParameterTangent
import Proposal.GeometricIncidenceChartDimension

/-! Time contraction of the first column's moving Cartier pole and its regular correction.
Prepared for fqlx with OpenAI ChatGPT assistance. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace CycleQ2ColumnCartierContraction
open HodgeComputer.CechDeRham KaehlerDifferential CycleQ2ColumnCartierFaces
  CycleQ2ThreefoldContractionAlongMap CycleQ2GeometricAffineOverlap
  CycleQ2ExteriorSectionNaturality CycleQ2RelativeColumn

variable {B S : Type} [CommRing B] [CommRing S] [Algebra ℂ B] [Algebra ℂ S]
  (f : B →ₐ[ℂ] S) (v : Ω[B⁄ℂ] →ₛₗ[f.toRingHom] S)

private theorem prepend_two (a b c : Ω[B⁄ℂ]) :
    deRhamWedge ℂ B 1 2 (embedOne a) (exteriorPower.ιMulti B 2 ![b,c]) =
      exteriorPower.ιMulti B 3 ![a,b,c] := by
  apply Subtype.ext
  change ExteriorAlgebra.ι B a * ExteriorAlgebra.ιMulti B 2 ![b,c] = ExteriorAlgebra.ιMulti B 3 ![a,b,c]
  simp [ExteriorAlgebra.ιMulti_apply]

theorem prepend_one (a b : Ω[B⁄ℂ]) :
    deRhamWedge ℂ B 1 1 (embedOne a) (exteriorPower.ιMulti B 1 ![b]) =
      exteriorPower.ιMulti B 2 ![a,b] := by
  apply Subtype.ext
  change ExteriorAlgebra.ι B a * ExteriorAlgebra.ιMulti B 1 ![b] = ExteriorAlgebra.ιMulti B 2 ![a,b]
  simp [ExteriorAlgebra.ιMulti_apply]

/-- Evaluate the time tangent before restricting the spatial slots to the fibre. -/
theorem contract_wedge (a : Ω[B⁄ℂ]) (ω : Forms B 2) :
    along 2 f v (deRhamWedge ℂ B 1 2 (embedOne a) ω) =
      v a • exteriorDifferentialMap f 2 ω -
        deRhamWedge ℂ S 1 1 (embedOne (differentialMap f a)) (along 1 f v ω) := by
  have hw : ω ∈ Submodule.span B (Set.range (exteriorPower.ιMulti B 2)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m,rfl⟩ := hz
    have hm : m = ![m 0,m 1] := by funext i; fin_cases i <;> rfl
    conv_lhs => rw [hm, prepend_two, along_wedge]
    conv_rhs => rw [hm, exteriorDifferentialMap_wedge, along_wedge]
    conv_lhs => apply Fin.sum_univ_three
    conv_rhs => arg 2; arg 2; apply Fin.sum_univ_two
    let α := differentialMap f a
    let β := differentialMap f (m 0)
    let γ := differentialMap f (m 1)
    change (1 : ℤ) • (v a • exteriorPower.ιMulti S 2 ![β,γ]) +
        (-1 : ℤ) • (v (m 0) • exteriorPower.ιMulti S 2 ![α,γ]) +
        (1 : ℤ) • (v (m 1) • exteriorPower.ιMulti S 2 ![α,β]) =
      v a • exteriorPower.ιMulti S 2 ![β,γ] - deRhamWedge ℂ S 1 1 (embedOne α)
        ((1 : ℤ) • (v (m 0) • exteriorPower.ιMulti S 1 ![γ]) +
          (-1 : ℤ) • (v (m 1) • exteriorPower.ιMulti S 1 ![β]))
    simp only [one_zsmul, neg_one_zsmul, map_add, map_neg, map_smul, prepend_one]
    abel
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy, smul_add]; abel
  | smul r x _ hx => simp [map_smulₛₗ, hx, smul_sub, smul_comm (v a)]

/-- Contracting a varying transition retains its time derivative as well as
the negative of its spatial logarithmic differential. -/
theorem contract_log (u : Bˣ) (ω : Forms B 2) :
    along 2 f v (deRhamWedge ℂ B 1 2 (embedOne (CycleQ2SegreCech.unitDlog ℂ u)) ω) =
      (f (↑u⁻¹ : B) * v (D ℂ B (u : B))) • exteriorDifferentialMap f 2 ω -
        deRhamWedge ℂ S 1 1
          (embedOne (CycleQ2SegreCech.unitDlog ℂ (Units.map f.toMonoidHom u))) (along 1 f v ω) := by
  rw [contract_wedge]
  simp only [CycleQ2SegreCech.unitDlog, map_smulₛₗ, differentialMap_smul, differentialMap_D]
  rfl

private theorem forms_surjective (hs : Function.Surjective f) (n : ℕ) :
    Function.Surjective (exteriorDifferentialMap f n) := by
  have one : Function.Surjective (differentialMap f) := by
    intro x
    have hx : x ∈ Submodule.span S (Set.range (D ℂ S)) := by
      rw [span_range_derivation]
      trivial
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨s,rfl⟩ := hz
      obtain ⟨b,rfl⟩ := hs s
      exact ⟨D ℂ B b, differentialMap_D f b⟩
    | zero => exact ⟨0, map_zero _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact ⟨a+b, map_add _ _ _⟩
    | smul s x _ hx =>
      obtain ⟨a,rfl⟩ := hs s
      obtain ⟨b,rfl⟩ := hx
      exact ⟨a • b, differentialMap_smul f a b⟩
  intro ω
  have hω : ω ∈ Submodule.span S (Set.range (exteriorPower.ιMulti S n)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hω using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨m,rfl⟩ := hz
    choose l hl using fun i => one (m i)
    exact ⟨exteriorPower.ιMulti B n l, (exteriorDifferentialMap_wedge f n l).trans
      (congrArg (exteriorPower.ιMulti S n) (funext hl))⟩
  | zero => exact ⟨0, map_zero _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b, map_add _ _ _⟩
  | smul s x _ hx =>
    obtain ⟨a,rfl⟩ := hs s
    obtain ⟨b,rfl⟩ := hx
    exact ⟨a • b, map_smulₛₗ _ _ _⟩

open CycleQ2IncidenceCartierFaces (markedCoefficients)
variable (x : Fin 5 → B) (i j : Fin 5)

/-- On an edge where the lifted tangent preserves the divisor ideal, subtracting
a regular form converts the contracted numerator into the marked pole numerator,
with the sign from passing the tangent across the first differential. -/
theorem tangent_pole (g : B) (h : S) (hg : v (D ℂ B g) = f g * h) :
    along 2 f v (CycleQ2ColumnCartierFaces.numerator markedCoefficients x g i j) -
      f g • (h • exteriorDifferentialMap f 2 (chartEdge markedCoefficients x 0 i j)) =
    -(deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (f g))) (along 1 f v (chartEdge markedCoefficients x 0 i j))) := by
  rw [CycleQ2ColumnCartierFaces.numerator, contract_wedge, hg, mul_smul, differentialMap_D]
  abel

/-- A unit change of divisor equation preserves the very same lifted curve
one-form. Its time derivative enters the regular correction explicitly. -/
theorem residue_change_frame (g : B) (u : Bˣ) (β : Forms S 1) (z : Forms S 2)
    (h : along 2 f v (numerator markedCoefficients x g i j) - f g • z =
      -(deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (f g))) β)) :
    ∃ z' : Forms S 2,
      along 2 f v (numerator markedCoefficients x ((u : B) * g) i j) - f ((u : B) * g) • z' =
        -(deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (f ((u : B) * g)))) β) := by
  let w := along 2 f v (numerator markedCoefficients x (u : B) i j)
  let d := deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (f (u : B)))) β
  refine ⟨z + f (↑u⁻¹ : B) • (w+d), ?_⟩
  have hP : numerator markedCoefficients x ((u : B) * g) i j =
      (u : B) • numerator markedCoefficients x g i j + g • numerator markedCoefficients x (u : B) i j := by
    simp only [CycleQ2ColumnCartierFaces.numerator, Derivation.leibniz, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  have hD : deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (f ((u : B) * g)))) β =
      f (u : B) • deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (f g))) β + f g • d := by
    simp only [map_mul, Derivation.leibniz, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, d]
  have hu : (f (u : B) * f g) * f (↑u⁻¹ : B) = f g := by
    rw [mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul]
  rw [hP, map_add, map_smulₛₗ, map_smulₛₗ, hD, map_mul, smul_add, smul_smul, hu, mul_smul, smul_add]
  change f (u : B) • _ + f g • w - (f (u : B) • (f g • z) + (f g • w + f g • d)) =
    -(f (u : B) • _ + f g • d)
  have hh := congrArg (fun a : Forms S 2 => f (u : B) • a) h
  simp only [smul_sub, smul_neg] at hh
  have eqn := congrArg (fun a : Forms S 2 => a - f g • d) hh
  abel_nf at eqn ⊢
  exact eqn

private theorem all_frames_of_residue (g : B) (P : Forms S 1 → Prop)
    (h : ∃ (β : Forms S 1) (z : Forms S 2), P β ∧
      along 2 f v (CycleQ2ColumnCartierFaces.numerator markedCoefficients x g i j) - f g • z =
        -(deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (f g))) β)) :
    ∃ β, P β ∧ ∀ u : Bˣ, ∃ z' : Forms S 2,
      along 2 f v (CycleQ2ColumnCartierFaces.numerator markedCoefficients x ((u : B)*g) i j) -
        f ((u : B)*g) • z' = -(deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (f ((u : B)*g)))) β) := by
  obtain ⟨β,z,hβ,hz⟩ := h
  exact ⟨β,hβ,fun u => residue_change_frame f v x i j g u β z hz⟩

section Time
variable [Algebra B S] [IsScalarTower ℂ B S]

/-- The normalized time slot recovers an arbitrary spatial form after reduction. -/
theorem contract_time (e : B) (he : algebraMap B S e = 0) (v : Derivation ℂ B S) (hv : v e = 1)
    (ω : Forms B 2) :
    ofDerivation 2 v (deRhamWedge ℂ B 1 2 (embedOne (D ℂ B e)) ω) =
      exteriorDifferentialMap (IsScalarTower.toAlgHom ℂ B S) 2 ω := by
  change along 2 _ (alongCovector v) _ = _
  rw [contract_wedge, alongCovector_D, hv, one_smul, differentialMap_D]
  change _ - deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (algebraMap B S e))) _ = _
  simp [he]

theorem contraction_surjective (e : B) (he : algebraMap B S e = 0) (v : Derivation ℂ B S)
    (hv : v e = 1) (hs : Function.Surjective (algebraMap B S)) : Function.Surjective (ofDerivation 2 v) := by
  intro ω
  obtain ⟨a,ha⟩ := forms_surjective (IsScalarTower.toAlgHom ℂ B S) hs 2 ω
  exact ⟨_, (contract_time e he v hv a).trans ha⟩

/-- Two lifts of the same marked tangent contract a three-form identically on
a surface. Their difference descends to an ordinary tangent on the surface. -/
theorem time_unique (e : B) (hs : Function.Surjective (algebraMap B S))
    (hk : RingHom.ker (algebraMap B S) = Ideal.span {e})
    [Subsingleton (Forms S 3)] (v w : Derivation ℂ B S) (he : v e = w e) :
    ofDerivation 2 v = ofDerivation 2 w := by
  have he0 : algebraMap B S e = 0 := hk.ge (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨δ, hδ⟩ := CycleQ2CurveNormalContraction.exists_tangent_derivation (v-w) hs (by
    intro r hr
    obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp (hk.le hr)
    change v _ - w _ = 0
    simp only [v.leibniz, w.leibniz, Algebra.smul_def e, he0, zero_mul, he, sub_self])
  have hz : ofDerivation 2 (v-w) = 0 := by
    apply LinearMap.ext
    intro ω
    change along 2 (IsScalarTower.toAlgHom ℂ B S) (alongCovector (v-w)) ω = 0
    rw [along_from_target 2 _ _ δ.liftKaehlerDifferential (by
      intro r
      rw [alongCovector_D, Derivation.liftKaehlerDifferential_comp_D]
      exact (hδ r).symm)]
    rw [Subsingleton.elim (exteriorDifferentialMap (IsScalarTower.toAlgHom ℂ B S) 3 ω) 0, map_zero]
  calc
    ofDerivation 2 v = ofDerivation 2 ((v-w)+w) := by rw [sub_add_cancel]
    _ = ofDerivation 2 w := by rw [ofDerivation_add, hz, zero_add]

variable {C : Type} [CommRing C] [Algebra ℂ C] [Algebra B C] [Algebra S C]
  [IsScalarTower ℂ S C] [IsScalarTower B S C] [IsScalarTower ℂ B C]
  [Module.Projective S (Ω[S⁄ℂ])]

omit [Module.Projective S (Ω[S⁄ℂ])] [IsScalarTower ℂ S C] [IsScalarTower ℂ B C] in
private theorem tangent_difference (e : B) (hs : Function.Surjective (algebraMap B S))
    (hk : RingHom.ker (algebraMap B S) = Ideal.span {e}) (d : Derivation ℂ B C) (hd : d e = 0) :
    ∃ δ : Derivation ℂ S C, ∀ r, δ (algebraMap B S r) = d r := by
  have he0 : algebraMap B S e = 0 := hk.ge (Ideal.subset_span (Set.mem_singleton _))
  have heC : algebraMap B C e = 0 := by
    rw [IsScalarTower.algebraMap_apply B S C, he0, map_zero]
  apply CycleQ2CurveNormalContraction.exists_tangent_derivation d hs
  intro r hr
  obtain ⟨a,rfl⟩ := Ideal.mem_span_singleton.mp (hk.le hr)
  simp only [d.leibniz, hd, Algebra.smul_def e, heC, zero_mul, smul_zero, add_zero]

/-- Adjust a surface velocity to a prescribed velocity along a closed subscheme.
Projectivity of the spatial differentials lifts their difference to the surface. -/
theorem lift_curve_velocity (e : B) (hs : Function.Surjective (algebraMap B S))
    (hk : RingHom.ker (algebraMap B S) = Ideal.span {e})
    (hc : Function.Surjective (algebraMap S C)) (v : Derivation ℂ B S) (w : Derivation ℂ B C)
    (he : w e = algebraMap S C (v e)) :
    ∃ u : Derivation ℂ B S, u e = v e ∧ ∀ r, algebraMap S C (u r) = w r := by
  let π := Algebra.linearMap S C
  let vC := (π.restrictScalars B).compDer v
  let d := w - vC
  have he0 : algebraMap B S e = 0 := hk.ge (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨δ,hδ⟩ := tangent_difference e hs hk d (sub_eq_zero.mpr he)
  obtain ⟨l,hl⟩ := Module.projective_lifting_property π δ.liftKaehlerDifferential hc
  let u := (l.compDer (D ℂ S)).compAlgebraMap B
  refine ⟨v + u, ?_, ?_⟩
  · change v e + l (D ℂ S (algebraMap B S e)) = v e
    rw [he0, map_zero, map_zero, add_zero]
  · intro r
    have h := LinearMap.congr_fun hl (D ℂ S (algebraMap B S r))
    change algebraMap S C (u r) = δ.liftKaehlerDifferential (D ℂ S (algebraMap B S r)) at h
    rw [Derivation.liftKaehlerDifferential_comp_D, hδ] at h
    change algebraMap S C (v r + u r) = w r
    rw [map_add, h]
    change algebraMap S C (v r) + (w r - algebraMap S C (v r)) = w r
    abel

omit [Module.Projective S (Ω[S⁄ℂ])] in
private theorem restrict_contraction (n : ℕ) (u : Derivation ℂ B S) (w : Derivation ℂ B C)
    (h : ∀ r, algebraMap S C (u r) = w r) (ω : Forms B (n+1)) :
    exteriorDifferentialMap (IsScalarTower.toAlgHom ℂ S C) n (ofDerivation n u ω) = ofDerivation n w ω := by
  have hid : exteriorDifferentialMap (AlgHom.id ℂ B) (n+1) ω = ω :=
    CycleQ2GeometricExteriorSheaf.exteriorMap_identity (AlgHom.id ℂ B).toRingHom
      (differentialSemilinearMap (AlgHom.id ℂ B)) (fun _ => rfl) (fun z => differentialMap_id z) (n+1) ω
  have hc := along_natural n (IsScalarTower.toAlgHom ℂ B S) (IsScalarTower.toAlgHom ℂ B C)
    (AlgHom.id ℂ B) (IsScalarTower.toAlgHom ℂ S C)
    (AlgHom.ext fun r => (IsScalarTower.algebraMap_apply B S C r).symm)
    (alongCovector u) (alongCovector w) (fun r => by
      change algebraMap S C (alongCovector u (D ℂ B r)) = alongCovector w (D ℂ B r)
      rw [alongCovector_D, alongCovector_D]
      exact h r) ω
  rw [hid] at hc
  exact hc

omit [Module.Projective S (Ω[S⁄ℂ])] in
/-- On a further affine open, equality of the time speeds suffices for
compatibility of the surface contractions. The restriction map may be a localization. -/
theorem restrict_time (e : B) (hs : Function.Surjective (algebraMap B S))
    (hk : RingHom.ker (algebraMap B S) = Ideal.span {e}) [Subsingleton (Forms S 3)]
    (u : Derivation ℂ B S) (w : Derivation ℂ B C) (he : w e = algebraMap S C (u e))
    (ω : Forms B 3) :
    exteriorDifferentialMap (IsScalarTower.toAlgHom ℂ S C) 2 (ofDerivation 2 u ω) = ofDerivation 2 w ω := by
  let π := IsScalarTower.toAlgHom ℂ S C
  let ρ := IsScalarTower.toAlgHom ℂ B C
  let f := IsScalarTower.toAlgHom ℂ B S
  let uC := ((Algebra.linearMap S C).restrictScalars B).compDer u
  let d := w - uC
  obtain ⟨δ,hδ⟩ := tangent_difference e hs hk d (sub_eq_zero.mpr he)
  have h := along_natural 2 ρ π f (AlgHom.id ℂ C)
    (AlgHom.ext fun r => IsScalarTower.algebraMap_apply B S C r)
    (alongCovector d) (alongCovector δ) (fun r => by
      change alongCovector d (D ℂ B r) = alongCovector δ (D ℂ S (algebraMap B S r))
      rw [alongCovector_D, alongCovector_D, hδ]) ω
  rw [Subsingleton.elim (exteriorDifferentialMap f 3 ω) 0, map_zero] at h
  have hi := CycleQ2GeometricExteriorSheaf.exteriorMap_identity (AlgHom.id ℂ C).toRingHom
    (differentialSemilinearMap (AlgHom.id ℂ C)) (fun _ => rfl) (fun z => differentialMap_id z)
    2 (ofDerivation 2 d ω)
  change exteriorDifferentialMap (AlgHom.id ℂ C) 2 (ofDerivation 2 d ω) = _ at hi
  have hz : ofDerivation 2 d ω = 0 := hi.symm.trans h
  have hw : w = d + uC := (sub_add_cancel w uC).symm
  calc
    _ = ofDerivation 2 uC ω := restrict_contraction 2 u uC (fun _ => rfl) ω
    _ = ofDerivation 2 w ω := by
      conv_rhs => rw [hw, ofDerivation_add]
      rw [LinearMap.add_apply, hz, zero_add]

/-- For any two-form on the thickening, a regular multiple of the reduced
equation accounts for the difference between the contracted numerator and
the negative adjunction numerator of its curve time coefficient. -/
theorem residue_lift_form (ω : Forms B 2) (e g : B) (hs : Function.Surjective (algebraMap B S))
    (hk : RingHom.ker (algebraMap B S) = Ideal.span {e})
    (hc : Function.Surjective (algebraMap S C))
    (hcurve : RingHom.ker (algebraMap S C) = Ideal.span {algebraMap B S g})
    (v : Derivation ℂ B S) (w : Derivation ℂ B C)
    (he : w e = algebraMap S C (v e)) (hg : w g = 0)
    [Subsingleton (Forms S 3)] :
    let f := IsScalarTower.toAlgHom ℂ B S
    let π := IsScalarTower.toAlgHom ℂ S C
    ∃ (β : Forms S 1) (z : Forms S 2),
      exteriorDifferentialMap π 1 β = ofDerivation 1 w ω ∧
      ofDerivation 2 v (deRhamWedge ℂ B 1 2 (embedOne (D ℂ B g)) ω) -
        f g • z = -(deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (f g))) β) := by
  dsimp only
  let f := IsScalarTower.toAlgHom ℂ B S
  obtain ⟨u,hu,huC⟩ := lift_curve_velocity e hs hk hc v w he
  have hmem : u g ∈ Ideal.span {algebraMap B S g} := hcurve ▸ (huC g).trans hg
  obtain ⟨a,ha⟩ := Ideal.mem_span_singleton.mp hmem
  refine ⟨ofDerivation 1 u ω, a • exteriorDifferentialMap f 2 ω, ?_, ?_⟩
  · exact restrict_contraction 1 u w huC ω
  · rw [time_unique e hs hk v u hu.symm]
    change along 2 f (alongCovector u) _ - _ = -(_)
    rw [contract_wedge, alongCovector_D, ha, mul_smul, differentialMap_D]
    let x := f g • (a • exteriorDifferentialMap f 2 ω)
    let y := deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (f g))) (along 1 f (alongCovector u) ω)
    change x - y - x = -y
    abel

/-- Specialization to the actual homogeneous double-pole edge. -/
theorem residue_lift (e g : B) (hs : Function.Surjective (algebraMap B S))
    (hk : RingHom.ker (algebraMap B S) = Ideal.span {e})
    (hc : Function.Surjective (algebraMap S C))
    (hcurve : RingHom.ker (algebraMap S C) = Ideal.span {algebraMap B S g})
    (v : Derivation ℂ B S) (w : Derivation ℂ B C)
    (he : w e = algebraMap S C (v e)) (hg : w g = 0)
    [Subsingleton (Forms S 3)] :
    let f := IsScalarTower.toAlgHom ℂ B S
    let π := IsScalarTower.toAlgHom ℂ S C
    let ω := chartEdge markedCoefficients x 0 i j
    ∃ (β : Forms S 1) (z : Forms S 2),
      exteriorDifferentialMap π 1 β = ofDerivation 1 w ω ∧
      ofDerivation 2 v (CycleQ2ColumnCartierFaces.numerator markedCoefficients x g i j) -
        f g • z = -(deRhamWedge ℂ S 1 1 (embedOne (D ℂ S (f g))) β) :=
  residue_lift_form (chartEdge markedCoefficients x 0 i j) e g hs hk hc hcurve v w he hg

end Time

private theorem standardSurfaceThree (S : Type) [CommRing S] [Algebra ℂ S]
    [Algebra.IsStandardSmoothOfRelativeDimension 2 ℂ S] : Subsingleton (Forms S 3) := by
  rcases subsingleton_or_nontrivial S with _ | _
  · exact Module.subsingleton S _
  let := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R := ℂ) (S := S) 2
  have hr := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := ℂ) (S := S) 2
  let b := Module.finBasis S (Ω[S⁄ℂ])
  exact exteriorPower.subsingleton_of_span_eq_top_of_card_lt b b.span_eq 3 (by
    simp [Module.finrank, hr])

open CycleQ2IncidenceChartDimension CycleQ2GeometricIncidenceProj
  CycleQ2IncidencePolynomialJacobianBinding

abbrev SeedMinor (b : Fin 4) (q : Fin 2 ↪ Option (Fin 3)) :=
  JacobianPatch (seedPoint (57 : ℂ) Complex.I) b q q.injective

/-- On every marked Jacobian patch, a time-normalized insertion into a moving
three-form is independent of its lift through the first-order thickening. -/
theorem seed_minor_time_unique (b : Fin 4) (q : Fin 2 ↪ Option (Fin 3))
    [Algebra B (SeedMinor b q)]
    [IsScalarTower ℂ B (SeedMinor b q)]
    (e : B) (hs : Function.Surjective (algebraMap B (SeedMinor b q)))
    (hk : RingHom.ker (algebraMap B (SeedMinor b q)) = Ideal.span {e})
    (v w : Derivation ℂ B (SeedMinor b q)) (he : v e = w e)
    : ofDerivation 2 v = ofDerivation 2 w := by
  let := patch_standardSmooth (seedPoint (57 : ℂ) Complex.I) b q q.injective
  let := standardSurfaceThree (SeedMinor b q)
  exact time_unique e hs hk v w he

section MarkedThickening
open scoped DualNumber TensorProduct
open CycleQ2FirstOrderChartReduction CycleQ2FirstOrderLocalizedReduction
  CycleQ2DualNumberRegularQuotient CycleQ2IncidenceDehomogenizedChart
  CycleQ2IncidenceEtaleParameter CycleQ2FirstOrderTensorReduction
  CycleQ2IncidenceChartSeedFiber

attribute [local instance] parameterFirstOrderAlgebra parameterFirstOrderModule
  parameterFirstOrderSMul parameterFirstOrderTower firstOrderTensorCommRing
  CycleQ2RelativeCurveChart.dehomogenizedCommRing CycleQ2IncidenceSeedFiber.seedAlgebra

variable (b : Fin 4) (q : Fin 2 ↪ Option (Fin 3))
private abbrev seed := seedPoint (57 : ℂ) Complex.I
private abbrev jac := (prePresentation seed b q q.injective).jacobian

private abbrev reduce := (surfaceChartReductionEquiv b).toRingHom.comp
  (Ideal.Quotient.mk (epsilonIdeal (k := ℂ) (FirstOrderSurfaceChart b)))

private theorem reduce_surj : Function.Surjective (reduce b) :=
  (surfaceChartReductionEquiv b).surjective.comp Ideal.Quotient.mk_surjective

private def liftJac := (reduce_surj b (jac b q)).choose
private theorem liftJac_spec : reduce b (liftJac b q) = jac b q :=
  (reduce_surj b (jac b q)).choose_spec

/-- Localize the actual dual-number surface at a lift of the marked Jacobian minor. -/
abbrev FirstOrderMinor := Localization.Away (liftJac b q)

private abbrev redEquiv := localizedReductionEquiv (liftJac b q) (surfaceChartReductionEquiv b)
  (jac b q) (liftJac_spec b q)

def minorReduction : FirstOrderMinor b q →+* SeedMinor b q :=
  (redEquiv b q).toRingHom.comp (Ideal.Quotient.mk (epsilonIdeal (k := ℂ) (FirstOrderMinor b q)))

private theorem minor_scalar (c : ℂ) :
    minorReduction b q (algebraMap ℂ (FirstOrderMinor b q) c) = algebraMap ℂ (SeedMinor b q) c := by
  change minorReduction b q (algebraMap (FirstOrderSurfaceChart b) (FirstOrderMinor b q)
    (algebraMap ℂ (FirstOrderSurfaceChart b) c)) = _
  rw [minorReduction, RingHom.comp_apply]
  change localizedReductionEquiv _ _ _ _ _ = _
  rw [localizedReductionEquiv_mk]
  change algebraMap _ _ (CycleQ2IncidenceChartSeedFiber.seedChartFiberEquiv b
    (epsilonReductionEquiv (DehomogenizedRing incidencePoint b)
      (Ideal.Quotient.mk _ ((algebraMap ℂ ℂ[ε] c) ⊗ₜ[ParameterAlgebra] (1 : DehomogenizedRing incidencePoint b))))) = _
  rw [epsilonReductionEquiv_tmul]
  change algebraMap _ _ (seedChartFiberEquiv b (algebraMap ℂ _ c)) = _
  rw [AlgEquiv.commutes]
  rfl

local instance reductionAlgebra : Algebra (FirstOrderMinor b q) (SeedMinor b q) :=
  (minorReduction b q).toAlgebra

local instance reductionTower : IsScalarTower ℂ (FirstOrderMinor b q) (SeedMinor b q) :=
  IsScalarTower.of_algebraMap_eq (fun c => (minor_scalar b q c).symm)

private theorem reduction_surj : Function.Surjective (minorReduction b q) :=
  (redEquiv b q).surjective.comp Ideal.Quotient.mk_surjective

private theorem reduction_ker : RingHom.ker (minorReduction b q) =
    epsilonIdeal (k := ℂ) (FirstOrderMinor b q) := by
  rw [minorReduction, RingHom.ker_comp_of_injective _ (redEquiv b q).injective, Ideal.mk_ker]

/-- On the marked surface itself, contractions of a first-order three-form
by lifts with the same epsilon velocity agree on every Jacobian patch. -/
theorem marked_time_unique (v w : Derivation ℂ (FirstOrderMinor b q) (SeedMinor b q))
    (he : v (algebraMap ℂ[ε] (FirstOrderMinor b q) ε) =
      w (algebraMap ℂ[ε] (FirstOrderMinor b q) ε)) : ofDerivation 2 v = ofDerivation 2 w :=
  seed_minor_time_unique b q _ (reduction_surj b q) (reduction_ker b q) v w he

private abbrev minorFiber := CycleQ2CurveParameterTangent.Fibre (k := ℂ) (FirstOrderMinor b q)

private def minorFiberEquiv : minorFiber b q ≃ₐ[ℂ] SeedMinor b q where
  __ := redEquiv b q
  commutes' := minor_scalar b q

private def fiberLinear : minorFiber b q →ₗ[FirstOrderMinor b q] SeedMinor b q where
  toFun := redEquiv b q
  map_add' := (redEquiv b q).map_add
  map_smul' a z := by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul]
    rfl

/-- A velocity exists on the actual first-order surface, with unit speed in the
original dual-number direction. Formal smoothness of the marked patch supplies
the splitting used to take the coefficient of epsilon. -/
theorem marked_velocity :
    ∃ v : Derivation ℂ (FirstOrderMinor b q) (SeedMinor b q),
      v (algebraMap ℂ[ε] (FirstOrderMinor b q) ε) = 1 := by
  let := CycleQ2FirstOrderChartFlatness.firstOrderSurfaceChart_flat b
  let := Module.Flat.trans ℂ[ε] (FirstOrderSurfaceChart b) (FirstOrderMinor b q)
  let := patch_standardSmooth seed b q q.injective
  let := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R := ℂ) (S := SeedMinor b q) 2
  let := Algebra.FormallySmooth.of_equiv (minorFiberEquiv b q).symm
  refine ⟨(fiberLinear b q).compDer (CycleQ2CurveParameterTangent.velocity (k := ℂ) (FirstOrderMinor b q)), ?_⟩
  change redEquiv b q (CycleQ2CurveParameterTangent.velocity (k := ℂ) (FirstOrderMinor b q) _) = 1
  rw [CycleQ2CurveParameterTangent.velocity_epsilon, map_one]

/-- Insert the unit time tangent and restrict the other two slots to the marked surface. -/
def markedContraction := ofDerivation 2 (marked_velocity b q).choose

set_option maxHeartbeats 1600000 in
/-- With epsilon in the first slot, contraction is ordinary reduction of the spatial slots. -/
theorem markedContraction_time (ω : Forms (FirstOrderMinor b q) 2) :
    markedContraction b q (deRhamWedge ℂ _ 1 2
      (embedOne (D ℂ _ (algebraMap ℂ[ε] (FirstOrderMinor b q) ε))) ω) =
      exteriorDifferentialMap (IsScalarTower.toAlgHom ℂ (FirstOrderMinor b q) (SeedMinor b q)) 2 ω := by
  apply contract_time _ _ (marked_velocity b q).choose (marked_velocity b q).choose_spec
  exact (reduction_ker b q).ge (Ideal.subset_span (Set.mem_singleton _))

set_option maxHeartbeats 1600000 in
/-- Every canonical two-form on the marked Jacobian patch is the contraction
of a moving three-form with the original time differential in the first slot. -/
theorem markedContraction_surjective : Function.Surjective (markedContraction b q) := by
  apply contraction_surjective _ _ (marked_velocity b q).choose (marked_velocity b q).choose_spec (reduction_surj b q)
  exact (reduction_ker b q).ge (Ideal.subset_span (Set.mem_singleton _))

theorem markedContraction_eq (v : Derivation ℂ (FirstOrderMinor b q) (SeedMinor b q))
    (hv : v (algebraMap ℂ[ε] (FirstOrderMinor b q) ε) = 1) :
    markedContraction b q = ofDerivation 2 v :=
  marked_time_unique b q _ v ((marked_velocity b q).choose_spec.trans hv.symm)

variable {C : Type} [CommRing C] [Algebra ℂ C] [Algebra (FirstOrderMinor b q) C]
  [Algebra (SeedMinor b q) C] [IsScalarTower ℂ (FirstOrderMinor b q) C]
  [IsScalarTower ℂ (SeedMinor b q) C] [IsScalarTower (FirstOrderMinor b q) (SeedMinor b q) C]

abbrev markedRow (t : Fin 3 → ℂ) (p : Fin 3) :=
  algebraMap (FirstOrderSurfaceChart b) (FirstOrderMinor b q) (firstOrderSectionRow t b p)

/-- The marked contraction is compatible with restriction to an affine overlap. -/
theorem markedContraction_restrict (w : Derivation ℂ (FirstOrderMinor b q) C)
    (hw : w (algebraMap ℂ[ε] (FirstOrderMinor b q) ε) = 1) (ω : Forms (FirstOrderMinor b q) 3) :
    exteriorDifferentialMap (IsScalarTower.toAlgHom ℂ (SeedMinor b q) C) 2 (markedContraction b q ω) =
      ofDerivation 2 w ω := by
  let := patch_standardSmooth seed b q q.injective
  let := standardSurfaceThree (SeedMinor b q)
  apply restrict_time (algebraMap ℂ[ε] (FirstOrderMinor b q) ε) (reduction_surj b q)
    (reduction_ker b q) (marked_velocity b q).choose w _ ω
  rw [(marked_velocity b q).choose_spec, map_one, hw]

/-- The original section row has the contracted first-column edge as its signed
residue. The input curve velocity has unit time speed and preserves this row. -/
theorem marked_section_residue (t : Fin 3 → ℂ) (p : Fin 3) (i j : Fin 5)
    (hc : Function.Surjective (algebraMap (SeedMinor b q) C))
    (w : Derivation ℂ (FirstOrderMinor b q) C)
    (hw : w (algebraMap ℂ[ε] (FirstOrderMinor b q) ε) = 1)
    (hg : w (markedRow b q t p) = 0)
    (hC : RingHom.ker (algebraMap (SeedMinor b q) C) = Ideal.span {minorReduction b q (markedRow b q t p)}) :
    let φ := (algebraMap (FirstOrderSurfaceChart b) (FirstOrderMinor b q)).comp
      (CycleQ2IncidenceCartierFaces.firstOrderInclusion b)
    let x := CycleQ2IncidenceCartierFaces.coordinates b φ
    let ω := chartEdge markedCoefficients x 0 i j
    let π := IsScalarTower.toAlgHom ℂ (SeedMinor b q) C
    ∃ (β : Forms (SeedMinor b q) 1) (z : Forms (SeedMinor b q) 2),
      exteriorDifferentialMap π 1 β = ofDerivation 1 w ω ∧
      markedContraction b q (CycleQ2ColumnCartierFaces.numerator markedCoefficients x (markedRow b q t p) i j) -
        minorReduction b q (markedRow b q t p) • z =
          -(deRhamWedge ℂ (SeedMinor b q) 1 1 (embedOne (D ℂ _ (minorReduction b q (markedRow b q t p)))) β) := by
  let := patch_standardSmooth seed b q q.injective
  let := Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth (R := ℂ) (S := SeedMinor b q) 2
  let := standardSurfaceThree (SeedMinor b q)
  apply residue_lift _ i j (algebraMap ℂ[ε] (FirstOrderMinor b q) ε) (markedRow b q t p)
    (reduction_surj b q) (reduction_ker b q) hc hC (marked_velocity b q).choose w _ hg
  rw [(marked_velocity b q).choose_spec, map_one, hw]

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- On the actual marked minor a single lift of the native curve edge works
in every unit multiple of its original Cartier frame. -/
theorem marked_residue_all_frames (t : Fin 3 → ℂ) (p : Fin 3) (i j : Fin 5)
    (hc : Function.Surjective (algebraMap (SeedMinor b q) C))
    (w : Derivation ℂ (FirstOrderMinor b q) C)
    (hw : w (algebraMap ℂ[ε] (FirstOrderMinor b q) ε) = 1)
    (hg : w (markedRow b q t p) = 0)
    (hC : RingHom.ker (algebraMap (SeedMinor b q) C) = Ideal.span {minorReduction b q (markedRow b q t p)}) :
    let φ := (algebraMap (FirstOrderSurfaceChart b) (FirstOrderMinor b q)).comp
      (CycleQ2IncidenceCartierFaces.firstOrderInclusion b)
    let x := CycleQ2IncidenceCartierFaces.coordinates b φ
    let π := IsScalarTower.toAlgHom ℂ (SeedMinor b q) C
    ∃ β : Forms (SeedMinor b q) 1,
      exteriorDifferentialMap π 1 β = ofDerivation 1 w (chartEdge markedCoefficients x 0 i j) ∧
      ∀ u : (FirstOrderMinor b q)ˣ, ∃ z : Forms (SeedMinor b q) 2,
        let g := (u : FirstOrderMinor b q) * markedRow b q t p
        markedContraction b q (CycleQ2ColumnCartierFaces.numerator markedCoefficients x g i j) -
          minorReduction b q g • z = -(deRhamWedge ℂ _ 1 1 (embedOne (D ℂ _ (minorReduction b q g))) β) := by
  exact all_frames_of_residue (IsScalarTower.toAlgHom ℂ (FirstOrderMinor b q) (SeedMinor b q))
    (alongCovector (marked_velocity b q).choose) _ i j (markedRow b q t p) _
    (marked_section_residue b q t p i j hc w hw hg hC)

end MarkedThickening

end CycleQ2ColumnCartierContraction
#print axioms CycleQ2ColumnCartierContraction.contract_log
#print axioms CycleQ2ColumnCartierContraction.markedContraction_time
#print axioms CycleQ2ColumnCartierContraction.markedContraction_surjective
#print axioms CycleQ2ColumnCartierContraction.residue_lift
#print axioms CycleQ2ColumnCartierContraction.tangent_pole
#print axioms CycleQ2ColumnCartierContraction.seed_minor_time_unique

#print axioms CycleQ2ColumnCartierContraction.marked_time_unique
#print axioms CycleQ2ColumnCartierContraction.markedContraction_eq
#print axioms CycleQ2ColumnCartierContraction.marked_section_residue
#print axioms CycleQ2ColumnCartierContraction.markedContraction_restrict
#print axioms CycleQ2ColumnCartierContraction.residue_change_frame
#print axioms CycleQ2ColumnCartierContraction.marked_residue_all_frames
