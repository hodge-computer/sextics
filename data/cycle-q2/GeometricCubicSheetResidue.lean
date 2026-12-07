import Proposal.GeometricMovingCurveDivisor
import Proposal.GeometricCubicTranslation
import Proposal.GeometricProtectedPencilAtlas
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! The three normal residues over the projection forgetting the weight-two
coordinate.  The formulas use ordinary derivatives, as in the protected
triple-pole vertex. -/

noncomputable section
namespace CycleQ2CubicSheetResidue
section Cubic
variable {K : Type} [Field K]

/-- Triple-pole vertex coefficient for numerator n W² at the root r, for
a cubic with leading coefficient m and remaining roots s and t. -/
def sheet (m n r s t : K) : K :=
  let u := (m * (r-s) * (r-t))⁻¹
  let f₂ := 2*m*(2*r-s-t)
  2*n*u^3 - 3*u^4*(2*n*r)*f₂ + n*r^2*(3*u^5*f₂^2 - u^4*(6*m))

/-- The trace along the cubic projection is zero before passing to cohomology. -/
theorem sheet_sum (m n r s t : K) (hm : m ≠ 0) (hrs : r ≠ s) (hst : s ≠ t) (hrt : r ≠ t) :
    sheet m n r s t + sheet m n s t r + sheet m n t r s = 0 := by
  have h₁ := sub_ne_zero.mpr hrs
  have h₂ := sub_ne_zero.mpr hst
  have h₃ := sub_ne_zero.mpr hrt
  simp only [sheet, show s - r = -(r-s) by ring, show t-s = -(s-t) by ring,
    show t-r = -(r-t) by ring, mul_neg, neg_mul, neg_neg, inv_neg]
  field_simp [hm, h₁, h₂, h₃]
  ring

end Cubic
end CycleQ2CubicSheetResidue
#print axioms CycleQ2CubicSheetResidue.sheet_sum

namespace CycleQ2CubicSheetResidue
open MvPolynomial HodgeComputer.CechDeRham
open CycleQ2PencilFiberBoundary (F spatialForm)
open CycleQ2ProtectedWeightedResidue (E t)
open CycleQ2ProtectedPencilSmooth (parameter)
open CycleQ2ProtectedPencilQuotient (equation numerator)
open CycleQ2ProtectedPencilVertex (homogeneousCoords value normalInverse)
open CycleQ2TriplePoleVertex (vertexCoefficient poleThreeVertex)
open CycleQ2DoublePoleWeights (sexticWeight)

abbrev Poly := MvPolynomial (Fin 5) F
private abbrev f : Poly := equation parameter
private abbrev p : Poly := numerator parameter
def lead : F := 1 + parameter^6
theorem lead_ne : lead ≠ 0 := by
  intro he
  apply CycleQ2ProtectedPencilSmooth.parameter_transcendental
  exact ⟨1+Polynomial.X^6, by intro hz; simpa using congrArg (Polynomial.eval (0:ℂ)) hz,
    by simpa [lead] using he⟩

private def quadPoly : Poly := C (algebraMap ℂ F (1/2) * parameter) * X 0 * X 2
private def linPoly : Poly := C (algebraMap ℂ F (1/2) * parameter) * X 1^3 * X 3
private def numPoly : Poly := C parameter * X 0^2 * X 1^2 * X 2^2 * X 3^2
private def gradPoly : Poly := 3 * C lead * X 4^2 + 2*quadPoly*X 4 + linPoly
private def midPoly : Poly := 3 * C lead * X 4 + quadPoly
private def discPoly : Poly := midPoly^2 - 4 * C lead * gradPoly

private theorem grad_formula : pderiv 4 f = gradPoly := by
  simp [f,equation,gradPoly,lead,quadPoly,linPoly,Derivation.leibniz,pderiv_X,smul_eq_mul,map_ofNat]
  ring
private theorem diff_two : pderiv 4 (2 : Poly) = 0 := by
  rw [show (2 : Poly) = C 2 from (map_ofNat C 2).symm, pderiv_C]
private theorem diff_three : pderiv 4 (3 : Poly) = 0 := by
  rw [show (3 : Poly) = C 3 from (map_ofNat C 3).symm, pderiv_C]
private theorem next_formula : pderiv 4 gradPoly = 2 * midPoly := by
  simp [diff_two,diff_three,gradPoly,midPoly,quadPoly,linPoly,Derivation.leibniz,pderiv_X,smul_eq_mul,map_ofNat]
  ring
private theorem last_formula : pderiv 4 (2 * midPoly) = 6 * C lead := by
  simp [diff_two,diff_three,midPoly,quadPoly,Derivation.leibniz,pderiv_X,smul_eq_mul,map_ofNat]
  ring
private theorem num_formula : p = numPoly * X 4^2 := by rfl
private theorem num_first : pderiv 4 p = 2 * numPoly * X 4 := by
  simp [num_formula,numPoly,Derivation.leibniz,pderiv_X,smul_eq_mul]
  ring
private theorem num_second : pderiv 4 (2 * numPoly * X 4) = 2 * numPoly := by
  simp [diff_two,numPoly,Derivation.leibniz,pderiv_X,smul_eq_mul]

/-- Both the gradient at the protected root and the discriminant of the
remaining quadratic are nonzero at the protected function-field point. -/
theorem unramified : value gradPoly ≠ 0 ∧ value discPoly ≠ 0 := by
  let L := AlgebraicClosure F
  let i := algebraMap F L
  have hm : i lead ≠ 0 := (map_ne_zero i).mpr lead_ne
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (-(1 + i lead)) (by decide : 0 < 6)
  let ev := eval₂Hom i ![1,a,0,0,1]
  have hf : ev f = 0 := by
    simp [ev,f,equation,ha,lead,i]
  have g : ev gradPoly = 3 * i lead := by simp [ev,gradPoly,quadPoly,linPoly]
  have m : ev midPoly = 3 * i lead := by simp [ev,midPoly,quadPoly]
  have d : ev discPoly = -3*(i lead)^2 := by
    simp only [discPoly,map_sub,map_pow,map_mul,map_ofNat,eval₂Hom_C,m,g,ev]
    ring
  have nonzero (q : Poly) (hq : ev q ≠ 0) : value q ≠ 0 := fun hz =>
    hq (CycleQ2ProtectedPencilSpecialization.vanishes_on_chart ev (by simp [ev])
      (by simp [ev]) hf q hz)
  exact ⟨nonzero _ (by rw [g]; exact mul_ne_zero (by norm_num) hm),
    nonzero _ (by rw [d]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hm))⟩

end CycleQ2CubicSheetResidue
#print axioms CycleQ2CubicSheetResidue.unramified

namespace CycleQ2CubicSheetResidue
open MvPolynomial HodgeComputer.CechDeRham
open CycleQ2PencilFiberBoundary (F spatialForm)
open CycleQ2ProtectedWeightedResidue (E)
open CycleQ2ProtectedPencilSmooth (parameter)
open CycleQ2ProtectedPencilVertex (homogeneousCoords value normalInverse)
open CycleQ2TriplePoleVertex (vertexCoefficient poleThreeVertex)
open CycleQ2DoublePoleWeights (sexticWeight)
private def invG (i : Fin 5) : E := if i = 4 then (value gradPoly)⁻¹ else normalInverse i
private def G := value gradPoly
private def B := value midPoly
private def N := value numPoly
private def R := value (X 4)
private def M := algebraMap F E lead
private theorem M_ne : M ≠ 0 := (map_ne_zero _).mpr lead_ne
private def density {k : Type} [CommRing k] (n r u f₂ m : k) : k :=
  2*n*u^3-3*u^4*(2*n*r)*f₂+n*r^2*(3*u^5*f₂^2-u^4*(6*m))
private def volume : deRhamModule F E 3 :=
  CycleQ2WeightedEdgeOrientation.signed (CycleQ2WeightedVertexOrientation.vertexOdd 4)
    (CycleQ2WeightedHorizontal.chartForm F sexticWeight homogeneousCoords 0 [1,2,3])
/-- Representative with the weight-two coordinate as normal. -/
def cubicForm : deRhamModule F E 3 := density N R G⁻¹ (2*B) M • volume
private theorem cubic_vertex : poleThreeVertex sexticWeight value f p invG 4 = cubicForm := by
  unfold poleThreeVertex
  rw [vertexCoefficient,grad_formula,next_formula,last_formula,num_first,num_second]
  simp only [num_formula,map_mul,map_pow,map_ofNat,aeval_C,aeval_X]
  change _ • volume = _ • volume
  congr 1
  simp [density,N,R,G,B,M,invG]
  ring
private theorem original_vertex : poleThreeVertex sexticWeight value f p invG 1 =
    (4 : F) • spatialForm F := by
  rw [← CycleQ2ProtectedPencilVertex.vertex_eq]
  rfl

/-- An explicit edge primitive changes from the original normal to the cubic projection. -/
theorem cubic_chart_edge : ∃ β : deRhamModule F E 2,
    deRhamDiff F E 2 β = cubicForm - (4 : F) • spatialForm F := by
  let u := invG
  have hf : f.IsWeightedHomogeneous sexticWeight 6 := by
    change CycleQ2ProtectedPencilAtlas.f.IsWeightedHomogeneous sexticWeight 6
    rw [← CycleQ2ProtectedPencilAtlas.equation_eq]
    exact CycleQ2GeometricHodgeThreefold.equation_homogeneous _
  have h₁ : u 1 * value (pderiv 1 f) = 1 := CycleQ2ProtectedPencilVertex.inverse_gradient
  have h₄ : u 4 * value (pderiv 4 f) = 1 := by
    rw [grad_formula]
    exact inv_mul_cancel₀ unramified.1
  refine ⟨CycleQ2TriplePoleMixed.poleThreeEdge F sexticWeight value f p u 1 4, ?_⟩
  rw [← cubic_vertex, ← original_vertex]
  exact CycleQ2TriplePoleVertex.vertex_difference sexticWeight value f p hf
    CycleQ2ProtectedPencilAtlas.numerator_homogeneous CycleQ2ProtectedPencilVertex.equation_vanishes
    (by decide) u 1 4 (by decide) (by decide) h₁ h₄

/-- Exactness of the cubic-normal representative suffices for the fixed certificate. -/
theorem certificate_of_cubic_form (h : ∃ β : deRhamModule F E 2, deRhamDiff F E 2 β = cubicForm) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  obtain ⟨β,hβ⟩ := h
  obtain ⟨η,hη⟩ := cubic_chart_edge
  apply CycleQ2PencilFiberBoundary.certificate_of_fiber_boundary
  refine ⟨(4 : F)⁻¹ • (β - η), ?_⟩
  rw [map_smul, map_sub, hβ, hη, sub_sub_cancel, inv_smul_smul₀ (by norm_num)]

end CycleQ2CubicSheetResidue
#print axioms CycleQ2CubicSheetResidue.certificate_of_cubic_form

namespace CycleQ2CubicSheetResidue
section Resolvent
variable {k : Type} [Field k] [CharZero k]

private def companion {S : Type} [CommRing S] (m b n r inv2m invGD d : S) : S :=
  let u := inv2m*(-b+d)
  let v := inv2m*(-b-d)
  density n (r+u) (m*invGD*v*d) (2*(b+3*m*u)) m

private theorem companion_sum (m b g n r d : k) (hm : m ≠ 0) (hg : g ≠ 0)
    (hd : d ≠ 0) (hq : d^2 = b^2-4*m*g) :
    density n r g⁻¹ (2*b) m +
      companion m b n r (2*m)⁻¹ (g*d^2)⁻¹ d +
      companion m b n r (2*m)⁻¹ (g*d^2)⁻¹ (-d) = 0 := by
  let u := (2*m)⁻¹*(-b+d)
  let v := (2*m)⁻¹*(-b-d)
  have h₂ : (2 : k) ≠ 0 := by norm_num
  have hs : m*(u+v) = -b := by dsimp [u,v]; field_simp; ring
  have hdif : m*(u-v) = d := by dsimp [u,v]; field_simp; ring
  have hp : m*u*v = g := by
    dsimp [u,v]; field_simp [hm]; linear_combination -hq
  have hu : u ≠ 0 := fun h => hg (by simpa [h] using hp.symm)
  have hv : v ≠ 0 := fun h => hg (by simpa [h] using hp.symm)
  have huv : u ≠ v := fun h => hd (by simpa [h] using hdif.symm)
  have h₀ : (r-(r+u)) = -u := by ring
  have h₁ : (r-(r+v)) = -v := by ring
  have hmain : density n r g⁻¹ (2*b) m = sheet m n r (r+u) (r+v) := by
    simp only [density,sheet,h₀,h₁, mul_neg,neg_mul,neg_neg]
    rw [hp, show 2*m*(2*r-(r+u)-(r+v)) = 2*b by linear_combination -2*hs]
  have hbranch (e x y : k) (ex : e ≠ 0) (ed : m*(x-y) = e) (prod : m*x*y = g)
      (hsum : m*(x+y) = -b) :
      density n (r+x) (m*(g*e^2)⁻¹*y*e) (2*(b+3*m*x)) m =
        sheet m n (r+x) (r+y) r := by
    have hinv : m*(g*e^2)⁻¹*y*e = (m*((r+x)-(r+y))*((r+x)-r))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [show m*((r+x)-(r+y))*((r+x)-r) = e*x by linear_combination x*ed]
      field_simp [hg, ex]
      linear_combination prod
    simp only [density,sheet, hinv]
    rw [show 2*m*(2*(r+x)-(r+y)-r) = 2*(b+3*m*x) by linear_combination -2*hsum]
  have hpos := hbranch d u v hd hdif hp hs
  have hneg := hbranch (-d) v u (neg_ne_zero.mpr hd)
    (by linear_combination -hdif) (by linear_combination hp) (by linear_combination hs)
  simp only [neg_sq] at hneg
  change density n r g⁻¹ (2*b) m + _ + _ = 0
  rw [hmain]
  unfold companion
  simp only [sub_neg_eq_add]
  rw [← sub_eq_add_neg (-b) d]
  rw [hpos, hneg]
  have hsflip : sheet m n (r+v) (r+u) r = sheet m n (r+v) r (r+u) := by
    unfold sheet; ring_nf
  rw [hsflip]
  exact sheet_sum m n r (r+u) (r+v) hm (by simpa using hu) (by simpa using huv)
    (by simpa using hv)

end Resolvent
end CycleQ2CubicSheetResidue

namespace CycleQ2CubicSheetResidue
open MvPolynomial HodgeComputer.CechDeRham
open CycleQ2PencilFiberBoundary (F)
open CycleQ2ProtectedWeightedResidue (E)

/-- The algebra describing the other two roots once the protected root is fixed. -/
def discriminant : E := B^2-4*M*G
abbrev PairAlgebra := QuadraticAlgebra E discriminant 0
private theorem discriminant_ne : discriminant ≠ 0 := by
  have h := unramified.2
  simpa only [discPoly,map_sub,map_pow,map_mul,map_ofNat,aeval_C,discriminant,B,M,G] using h

private def atCompanion {S : Type} [CommRing S] [Algebra E S] (d : S) : S :=
  let i := algebraMap E S
  companion (i M) (i B) (i N) (i R) (i (2*M)⁻¹) (i (G*discriminant)⁻¹) d

private theorem map_companion {S T : Type} [CommRing S] [CommRing T] [Algebra E S] [Algebra E T]
    (f : S →ₐ[E] T) (d : S) : f (atCompanion d) = atCompanion (f d) := by
  simp only [atCompanion,companion,density,map_mul,map_sub,map_add,map_pow,map_neg,map_ofNat,
    AlgHom.commutes]

/-- Difference between the cubic vertex on the original sheet and the vertex on
the other sheet specified by the universal root of the quadratic discriminant. -/
def differenceForm : deRhamModule F PairAlgebra 3 :=
  deRhamMap (IsScalarTower.toAlgHom F E PairAlgebra) 3 cubicForm -
    atCompanion (QuadraticAlgebra.omega : PairAlgebra) • deRhamMap (IsScalarTower.toAlgHom F E PairAlgebra) 3 volume

private abbrev L := AlgebraicClosure E
private def sheetEval (d : L) (h : d^2 = algebraMap E L discriminant) : PairAlgebra →ₐ[E] L :=
  QuadraticAlgebra.lift ⟨d, by simpa [pow_two,Algebra.smul_def] using h⟩

private theorem eval_omega (d : L) (h : d^2 = algebraMap E L discriminant) :
    sheetEval d h QuadraticAlgebra.omega = d := by
  simp [sheetEval,QuadraticAlgebra.lift_apply_apply]

private theorem pull_difference {k A S T : Type} [Field k] [CommRing A] [CommRing S]
    [CommRing T] [Algebra k A] [Algebra k S] [Algebra k T]
    (i : A →ₐ[k] S) (j : S →ₐ[k] T) (e : A →ₐ[k] T) (he : j.comp i = e)
    (ρ v : deRhamModule k A 3) (c : S) (b : T) (hc : j c = b) :
    deRhamMap j 3 (deRhamMap i 3 ρ - c • deRhamMap i 3 v) =
      deRhamMap e 3 ρ - b • deRhamMap e 3 v := by
  subst e
  subst b
  rw [map_sub,deRhamMap_smul,deRhamMap_comp]
  rfl

private theorem eval_difference (d : L) (h : d^2 = algebraMap E L discriminant) :
    deRhamMap ((sheetEval d h).restrictScalars F) 3 differenceForm =
      deRhamMap (IsScalarTower.toAlgHom F E L) 3 cubicForm -
        atCompanion d • deRhamMap (IsScalarTower.toAlgHom F E L) 3 volume := by
  refine pull_difference (IsScalarTower.toAlgHom F E PairAlgebra) ((sheetEval d h).restrictScalars F)
    (IsScalarTower.toAlgHom F E L) ?_ cubicForm volume (atCompanion QuadraticAlgebra.omega) (atCompanion d) ?_
  · ext x
    exact (sheetEval d h).commutes x
  · exact (map_companion (sheetEval d h) _).trans (congrArg atCompanion (eval_omega d h))

private theorem sum_companions (d : L) (h : d^2 = algebraMap E L discriminant) :
    algebraMap E L (density N R G⁻¹ (2*B) M) + atCompanion d + atCompanion (-d) = 0 := by
  let i := algebraMap E L
  have hm : i M ≠ 0 := (map_ne_zero i).mpr M_ne
  have hg : i G ≠ 0 := (map_ne_zero i).mpr unramified.1
  have hd : d ≠ 0 := by
    intro z
    exact (map_ne_zero i).mpr discriminant_ne (by simpa [z] using h.symm)
  have hq : d^2 = (i B)^2 - 4*i M*i G := by simpa [discriminant,i,map_ofNat] using h
  have H := companion_sum (i M) (i B) (i G) (i N) (i R) d hm hg hd hq
  simp only [atCompanion,density,map_add,map_sub,map_mul,map_pow,map_inv₀,map_ofNat] at H ⊢
  simpa only [h, i] using H

private theorem boundary_of_triple {k V W : Type} [Field k] [CharZero k]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (D : V →ₗ[k] W) (v : V) (x : W) (hv : D v = x+x+x) :
    ∃ y : V, D y = x := by
  refine ⟨(3 : k)⁻¹ • v, ?_⟩
  rw [map_smul,hv,show x+x+x = (3 : k) • x by module,inv_smul_smul₀ (by norm_num)]

private theorem recover_pair {k T V W : Type} [Field k] [CharZero k] [Field T]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] [Module T W]
    (D : V →ₗ[k] W) (x y : V) (ω v : W) (c a b : T)
    (hx : D x = ω-a • v) (hy : D y = ω-b • v) (hs : a+b = -c) (hc : ω = c • v) :
    ∃ z : V, D z = ω := by
  apply boundary_of_triple D (x+y)
  rw [map_add,hx,hy,sub_add_sub_comm,← add_smul,hs,neg_smul,← hc,sub_neg_eq_add]

/-- A single two-form on the quadratic algebra whose derivative is the universal
sheet difference gives the certificate. Evaluation at the two roots yields two
equalities; the cubic trace identity recovers three times the original class. -/
theorem certificate_of_sheet_difference
    (h : ∃ η : deRhamModule F PairAlgebra 2, deRhamDiff F PairAlgebra 2 η = differenceForm) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  obtain ⟨η,hη⟩ := h
  obtain ⟨d,hd⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap E L discriminant) (by decide : 0 < 2)
  have hn : (-d)^2 = algebraMap E L discriminant := by simpa using hd
  let pull := deRhamMap (IsScalarTower.toAlgHom F E L) 3
  have he (e : L) (hh : e^2 = algebraMap E L discriminant) :
      deRhamDiff F L 2 (deRhamMap ((sheetEval e hh).restrictScalars F) 2 η) =
        pull cubicForm - atCompanion e • pull volume := by
    let j := (sheetEval e hh).restrictScalars F
    exact (deRhamMap_diff j 2 η).symm.trans ((congrArg (deRhamMap j 3) hη).trans (eval_difference e hh))
  have hsum : atCompanion d + atCompanion (-d) = -(algebraMap E L (density N R G⁻¹ (2*B) M)) := by
    linear_combination sum_companions d hd
  have hc : pull cubicForm = algebraMap E L (density N R G⁻¹ (2*B) M) • pull volume :=
    deRhamMap_smul (IsScalarTower.toAlgHom F E L) 3 _ _
  apply certificate_of_cubic_form
  apply (CycleQ2PencilAlgebraicDescent.exact_algebraic_pull_iff F E L 2 cubicForm).mp
  exact recover_pair (deRhamDiff F L 2) _ _ (pull cubicForm) (pull volume)
    _ _ _ (he d hd) (he (-d) hn) hsum hc

end CycleQ2CubicSheetResidue
#print axioms CycleQ2CubicSheetResidue.certificate_of_sheet_difference

namespace CycleQ2CubicSheetResidue
open MvPolynomial
open CycleQ2PencilFiberBoundary (F)
open CycleQ2ProtectedWeightedResidue (E t)
open CycleQ2ProtectedPencilVertex (value homogeneousCoords)
open CycleQ2ProtectedPencilQuotient (equation)
set_option synthInstance.maxHeartbeats 100000 in
private theorem cubic_taylor {K : Type} [Field K] [Algebra F K] (a y b r x : K) :
    let v : Fin 5 → K := ![1,a,y,b,r]
    aeval ![1,a,y,b,r+x] f = aeval v f +
      x * (aeval v gradPoly + aeval v midPoly*x + algebraMap F K lead*x^2) := by
  dsimp only
  simp [f,equation,gradPoly,midPoly,quadPoly,linPoly,lead,map_ofNat]
  ring

private theorem shift_equation (x : AlgebraicClosure E) :
    let i := algebraMap E (AlgebraicClosure E)
    aeval ![1,i (t 0),i (t 2),i (t 3),i R+x] f = x*(i G + i B*x + i M*x^2) := by
  let i := algebraMap E (AlgebraicClosure E)
  let v : Fin 5 → AlgebraicClosure E := ![1,i (t 0),i (t 2),i (t 3),i (t 1)]
  have tr (p : Poly) : i (value p) = aeval v p := by
    change (IsScalarTower.toAlgHom F E (AlgebraicClosure E)) (aeval homogeneousCoords p) = _
    rw [comp_aeval_apply]
    have hv : (fun j => IsScalarTower.toAlgHom F E (AlgebraicClosure E) (homogeneousCoords j)) = v := by
      funext j
      fin_cases j <;> simp [v,homogeneousCoords,i]
    rw [hv]
  have hz : aeval v f = 0 := (tr f).symm.trans ((congrArg i CycleQ2ProtectedPencilVertex.equation_vanishes).trans (map_zero i))
  have hm : i M = algebraMap F (AlgebraicClosure E) lead := (IsScalarTower.algebraMap_apply F E _ _).symm
  have hr : R = t 1 := by simp [R,value,homogeneousCoords]
  dsimp only
  rw [hr,cubic_taylor]
  change aeval v f + _ = x*(i (value gradPoly)+i (value midPoly)*x+i M*x^2)
  rw [hz,zero_add,tr,tr,hm]

/-- Substituting either square root in the companion formula gives an actual
second point on the protected cubic with the same three base coordinates. -/
theorem companion_on_cubic (d : AlgebraicClosure E)
    (hd : d^2 = algebraMap E (AlgebraicClosure E) discriminant) :
    let i := algebraMap E (AlgebraicClosure E)
    let x := (2*i M)⁻¹*(-i B+d)
    aeval ![1,i (t 0),i (t 2),i (t 3),i R+x] f = 0 ∧ x ≠ 0 := by
  let i := algebraMap E (AlgebraicClosure E)
  have hm : i M ≠ 0 := (map_ne_zero i).mpr M_ne
  have hg : i G ≠ 0 := (map_ne_zero i).mpr unramified.1
  have hq : d^2 = (i B)^2 - 4*i M*i G := by simpa [i,discriminant,map_ofNat] using hd
  let x := (2*i M)⁻¹*(-i B+d)
  have he : i G + i B*x + i M*x^2 = 0 := by
    dsimp only [x]
    field_simp [hm]
    linear_combination hq
  constructor
  · rw [shift_equation,he,mul_zero]
  · change x ≠ 0
    intro hx
    exact hg (by simpa [hx] using he)

end CycleQ2CubicSheetResidue
#print axioms CycleQ2CubicSheetResidue.companion_on_cubic

namespace CycleQ2CubicSheetResidue
open MvPolynomial
open CycleQ2ProtectedWeightedResidue (E)
open CycleQ2ProtectedPencilVertex (value)

set_option synthInstance.maxHeartbeats 100000 in
/-- In the cubic normal direction, the part of n W² proportional to F' has zero
triple-pole vertex. Only the linear remainder of the numerator contributes. -/
theorem linear_remainder_density :
    let q := value quadPoly
    let c := value linPoly
    let p₀ := -(N/(3*M))*(2*q*R+c)
    let p₁ := -(N/(3*M))*(2*q)
    density N R G⁻¹ (2*B) M =
      -3 * G⁻¹^4 * p₁ * (2*B) + p₀*(3*G⁻¹^5*(2*B)^2-G⁻¹^4*(6*M)) := by
  have hg : G = 3*M*R^2+2*(value quadPoly)*R+value linPoly := by
    simp only [G,gradPoly,map_add,map_mul,map_pow,map_ofNat,aeval_C,R,M]
  have hb : B = 3*M*R+value quadPoly := by
    simp only [B,midPoly,map_add,map_mul,map_ofNat,aeval_C,R,M]
  dsimp only [density]
  field_simp [M_ne, show G ≠ 0 from unramified.1]
  rw [hg,hb]
  ring

end CycleQ2CubicSheetResidue
#print axioms CycleQ2CubicSheetResidue.linear_remainder_density

namespace CycleQ2CubicSheetResidue
open MvPolynomial
open CycleQ2PencilFiberBoundary (F)
open CycleQ2ProtectedWeightedResidue (E)
open CycleQ2ProtectedPencilVertex (value)
open CycleQ2ProtectedPencilSmooth (parameter parameter_transcendental)
open CycleQ2ProtectedPencilQuotient (equation)

private theorem parameter_ne : parameter ≠ 0 := by
  intro h
  exact parameter_transcendental ⟨Polynomial.X, Polynomial.X_ne_zero, by simpa using h⟩

private theorem num_ne : N ≠ 0 := by
  let T := AlgebraicClosure F
  let i := algebraMap F T
  let z := i parameter
  let m := i lead
  have hm : m ≠ 0 := (map_ne_zero i).mpr lead_ne
  let c := i (algebraMap ℂ F (1/2))
  have hc : c = 1/2 := by simp only [c,map_div₀,map_one,map_ofNat]
  let p : Polynomial T := Polynomial.C m * Polynomial.X^3 + Polynomial.C (c*z)*Polynomial.X^2 +
    Polynomial.C (c*z)*Polynomial.X + Polynomial.C (4+c)
  have hp : p.natDegree = 3 := by dsimp only [p]; compute_degree!
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_root p (Polynomial.degree_ne_of_natDegree_ne (by omega : p.natDegree ≠ 0))
  change p.eval r = 0 at hr
  simp only [p,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X] at hr
  have hr₀ : r ≠ 0 := by intro he; norm_num [he,hc] at hr
  let ev := eval₂Hom i ![1,1,1,1,r]
  have hf : ev f = 0 := by
    simp [ev,f,equation,map_ofNat]
    dsimp only [m,z,c,lead] at hr
    simp [map_ofNat] at hr
    linear_combination hr
  intro hn
  have h := CycleQ2ProtectedPencilSpecialization.vanishes_on_chart ev (by simp [ev])
    (by simpa [ev] using hr₀) hf numPoly hn
  exact (map_ne_zero i).mpr parameter_ne (by simpa [ev,numPoly] using h)

private def scalarNumerator : Poly :=
  2*gradPoly^2 - 12*X 4*midPoly*gradPoly + X 4^2*(12*midPoly^2-6*C lead*gradPoly)

set_option synthInstance.maxHeartbeats 100000 in
private theorem scalarNumerator_ne : value scalarNumerator ≠ 0 := by
  let T := AlgebraicClosure F
  let i := algebraMap F T
  let z := i parameter
  let m := i lead
  let c := i (algebraMap ℂ F (1/2))
  have hc : c = 1/2 := by simp only [c,map_div₀,map_one,map_ofNat]
  have hz : z ≠ 0 := (map_ne_zero i).mpr parameter_ne
  have hs : 12 * lead + parameter ≠ 0 := by
    intro he
    apply parameter_transcendental
    refine ⟨12*(1+Polynomial.X^6)+Polynomial.X, ?_, ?_⟩
    · intro h
      have := congrArg (Polynomial.eval (0:ℂ)) h
      norm_num at this
    · simpa [lead,map_ofNat] using he
  have hm : 12*m + z ≠ 0 := by simpa [m,z,map_ofNat] using (map_ne_zero i).mpr hs
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (-(2+m+c*z)) (by decide : 0<6)
  let ev := eval₂Hom i ![1,a,1,0,1]
  have hf : ev f = 0 := by
    simp [ev,f,equation,ha,m,c,z,lead]
    ring
  have hgrad : ev gradPoly = 3*m+2*c*z := by simp [ev,gradPoly,quadPoly,linPoly,m,c,z]; ring
  have hmid : ev midPoly = 3*m+c*z := by simp [ev,midPoly,quadPoly,m,c,z]
  have hw : ev (X 4) = 1 := by simp [ev]
  have hl : ev (C lead) = m := by simp [ev,m]
  have hn : ev scalarNumerator = -z*(12*m+z) := by
    simp only [scalarNumerator,map_add,map_sub,map_mul,map_pow,map_ofNat,hgrad,hmid,hw,hl,hc]
    ring
  intro he
  exact (mul_ne_zero (neg_ne_zero.mpr hz) hm) (hn.symm.trans
    (CycleQ2ProtectedPencilSpecialization.vanishes_on_chart ev (by simp [ev]) (by simp [ev]) hf _ he))

set_option synthInstance.maxHeartbeats 100000 in
/-- The protected sheet has nonzero scalar residue even though the sum over
all three sheets vanishes. -/
theorem protected_density_ne_zero : density N R G⁻¹ (2*B) M ≠ 0 := by
  have h : density N R G⁻¹ (2*B) M * G^5 = N*value scalarNumerator := by
    have hg : G ≠ 0 := unramified.1
    simp only [density,scalarNumerator,map_add,map_sub,map_mul,map_pow,map_ofNat,aeval_C]
    change _ = N*(2*G^2-12*R*B*G+R^2*(12*B^2-6*M*G))
    field_simp [hg]
    ring
  intro he
  exact (mul_ne_zero num_ne scalarNumerator_ne) (by simpa [he] using h.symm)

end CycleQ2CubicSheetResidue
#print axioms CycleQ2CubicSheetResidue.protected_density_ne_zero

namespace CycleQ2CubicProjection
open MvPolynomial

variable {k : Type} [Field k] [CharZero k]
abbrev Base (k : Type) [Field k] := MvPolynomial (Fin 3) k

/-- Coefficients of the protected cubic in the coordinates (a,y,b) on x = 1. -/
def model (z : k) : Cubic (Base k) :=
  ⟨C (1+z^6), C (z/2)*X 1, C (z/2)*X 0^3*X 2,
    1+X 0^6+X 1^6+X 2^6+C (1/2)*X 0*X 1*X 2⟩

def baseDiscriminant (z : k) := (model z).discr

theorem chart_equation [Algebra ℂ k] (z a y b w : k) :
    aeval ![1,a,y,b,w] (CycleQ2ProtectedPencilQuotient.equation z) =
      (((model z).map (eval ![a,y,b])).toPoly).eval w := by
  simp [model,Cubic.map,Cubic.toPoly,CycleQ2ProtectedPencilQuotient.equation,map_ofNat]
  ring

private theorem base_nonsquare (z : k) (hz : z ≠ 0) : ¬ IsSquare (baseDiscriminant z) := by
  let L := AlgebraicClosure k
  let i := algebraMap k L
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (-2:L) (by decide : 0<6)
  have hn : b ≠ 0 := by intro he; norm_num [he] at hb
  let ev : Base k →+* L := eval₂Hom i ![0,1,b]
  let δ := pderiv (R := k) (2:Fin 3)
  have hh : ev (baseDiscriminant z) = 0 := by
    simp [ev,baseDiscriminant,model,Cubic.discr,hb,map_ofNat]
    ring
  have hd : ev (δ (baseDiscriminant z)) = -3*(i z)^3*b^5 := by
    simp [δ,ev,baseDiscriminant,model,Cubic.discr,Derivation.leibniz,pderiv_X,smul_eq_mul,hb,map_ofNat]
    ring
  rintro ⟨r,hr⟩
  rw [hr,map_mul] at hh
  have hzero : ev r = 0 := by rcases mul_eq_zero.mp hh with h|h <;> exact h
  simp only [hr,Derivation.leibniz,smul_eq_mul,map_add,map_mul,hzero,zero_mul,zero_add] at hd
  have hi : i z ≠ 0 := (map_ne_zero i).mpr hz
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (-3:L) ≠ 0) (pow_ne_zero 3 hi)) (pow_ne_zero 5 hn)) hd.symm

/-- The generic cubic discriminant is nonsquare even after rational
denominators in the three base coordinates are allowed. -/
theorem fraction_discriminant_nonsquare (z : k) (hz : z ≠ 0) :
    ¬ IsSquare (algebraMap (Base k) (FractionRing (Base k)) (baseDiscriminant z)) := by
  let R := Base k
  let K := FractionRing R
  let i := algebraMap R K
  rintro ⟨x,hx⟩
  have hi : IsIntegral R x := by
    refine ⟨Polynomial.X^2-Polynomial.C (baseDiscriminant z),
      Polynomial.monic_X_pow_sub_C _ (by decide), ?_⟩
    change Polynomial.aeval x (Polynomial.X^2-Polynomial.C (baseDiscriminant z)) = 0
    rw [map_sub,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,pow_two]
    exact sub_eq_zero.mpr hx.symm
  obtain ⟨r,hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  apply base_nonsquare z hz
  refine ⟨r,(IsFractionRing.injective R K) ?_⟩
  rw [map_mul,hr]
  exact hx

end CycleQ2CubicProjection
#print axioms CycleQ2CubicProjection.fraction_discriminant_nonsquare

section
set_option synthInstance.maxHeartbeats 100000

namespace CycleQ2CubicSheetResidue
open MvPolynomial HodgeComputer.CechDeRham
open CycleQ2PencilFiberBoundary (F)
open CycleQ2ProtectedWeightedResidue (E t)
open CycleQ2ProtectedPencilSmooth (parameter)
open CycleQ2ProtectedPencilQuotient (equation)
open CycleQ2ProtectedPencilVertex (value homogeneousCoords)
open CycleQ2CubicSheetIntegration

private abbrev ca := t 0
private abbrev cy := t 2
private abbrev cb := t 3
private abbrev ch : E := algebraMap F E (algebraMap ℂ F (1/2))
private abbrev cz : E := algebraMap F E parameter
private abbrev cq := quad ch cz cy
private abbrev cc := lin ch cz ca cb
private abbrev cd := constantTerm ch ca cy cb
private abbrev cJ := jac ch ca cy cb

set_option synthInstance.maxHeartbeats 100000 in
private theorem chart_data :
    value quadPoly=cq ∧ value linPoly=cc ∧ N=numerator cz ca cy cb ∧ R=t 1 := by
  simp [quadPoly,linPoly,N,numPoly,R,value,homogeneousCoords,cq,cc,quad,lin,numerator,
    cz,ch,ca,cb,cy,map_ofNat]

private theorem root_equation : M*R^3+cq*R^2+cc*R+cd=0 := by
  have he := CycleQ2ProtectedPencilVertex.equation_vanishes
  simp [value,homogeneousCoords,equation] at he
  rw [chart_data.2.2.2]
  simp [M,lead,cq,cc,cd,quad,lin,constantTerm,cz,ch,ca,cy,cb]
  linear_combination he

set_option synthInstance.maxHeartbeats 100000 in
private theorem root_gradient : G=CycleQ2CubicSheetIntegration.slope M cq cc R ∧ B=3*M*R+cq := by
  obtain ⟨hq,hc,_,_⟩ := chart_data
  simp only [G,B,gradPoly,midPoly,map_add,map_mul,map_pow,map_ofNat,aeval_C,hq,hc,CycleQ2CubicSheetIntegration.slope,R,M,and_self]

private theorem jac_ne_zero : cJ ≠ 0 := by
  let T := AlgebraicClosure F
  let i := algebraMap F T
  have hn : 1+lead ≠ 0 := by
    intro he
    apply CycleQ2ProtectedPencilSmooth.parameter_transcendental
    refine ⟨1+(1+Polynomial.X^6),?_,?_⟩
    · intro hx
      have hx' := congrArg (Polynomial.eval (0:ℂ)) hx
      norm_num at hx'
    · simpa [lead] using he
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (-(1+i lead)) (by decide : 0<6)
  have hn' : 1+i lead ≠ 0 := by simpa using (map_ne_zero i).mpr hn
  have ha' : a ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 6≠0)] at ha
    exact hn' (by linear_combination ha)
  let ev := eval₂Hom i ![1,a,0,0,1]
  let p : Poly := 6*X 1^6-18*X 3^6-2*C (algebraMap ℂ F (1/2))*X 1*X 2*X 3
  have hf : ev f = 0 := by simp [ev,f,equation,ha,lead,i]
  have hp : value p = cJ := by
    simp [value,p,cJ,jac,ch,ca,cy,cb,homogeneousCoords,map_ofNat]
  intro hz
  have hh := CycleQ2ProtectedPencilSpecialization.vanishes_on_chart ev (by simp [ev]) (by simp [ev]) hf p (hp.trans hz)
  exact (mul_ne_zero (by norm_num : (6:T)≠0) (pow_ne_zero 6 ha')) (by simpa [ev,p,map_ofNat] using hh)

private theorem chart_volume : volume = -vol F E ca cy cb := by
  apply Subtype.ext
  change -(CycleQ2WeightedHorizontal.horizontal _ _ _) = -ExteriorAlgebra.ιMulti E 3 _
  simp [CycleQ2WeightedHorizontal.horizontal,CycleQ2WeightedHorizontal.wedge,
    CycleQ2DoublePoleWeights.sexticWeight,homogeneousCoords,ca,cy,cb,
    ExteriorAlgebra.ιMulti_apply,Matrix.vecTail]

end CycleQ2CubicSheetResidue

namespace CycleQ2CubicSheetResidue
open HodgeComputer.CechDeRham
open CycleQ2PencilFiberBoundary (F)
open CycleQ2ProtectedWeightedResidue (E)
open CycleQ2CubicSheetIntegration

private abbrev inc := algebraMap E PairAlgebra
private abbrev extF := IsScalarTower.toAlgHom F E PairAlgebra
private abbrev rootD := (QuadraticAlgebra.omega : PairAlgebra)
private def shift := inc (2*M)⁻¹*(-inc B+rootD)
private def otherR := inc R+shift
private def otherInv := inc M * inc (G*discriminant)⁻¹ * (inc (2*M)⁻¹*(-inc B-rootD)) * rootD
private abbrev aq := quad (inc ch) (inc cz) (inc cy)
private abbrev ac := lin (inc ch) (inc cz) (inc ca) (inc cb)
private abbrev ad := constantTerm (inc ch) (inc ca) (inc cy) (inc cb)
private abbrev rCurv := curvature (inc M) aq (inc R)
private abbrev sCurv := curvature (inc M) aq otherR
private abbrev P₀ := jetZero (inc R) (inc G⁻¹)-jetZero otherR otherInv
private abbrev P₁ := jetOne (inc R) (inc G⁻¹) rCurv-jetOne otherR otherInv sCurv
private abbrev P₂ := jetTwo (inc M) (inc R) (inc G⁻¹) rCurv-jetTwo (inc M) otherR otherInv sCurv
private abbrev num := numerator (inc cz) (inc ca) (inc cy) (inc cb)
private abbrev j₁ := jacOne (inc ch) (inc ca) (inc cy) (inc cb)
private abbrev j₂ := jacTwo (inc ch) (inc ca) (inc cy) (inc cb)
private abbrev μ := vol F PairAlgebra (inc ca) (inc cy) (inc cb)

private theorem pairs :
    inc M*(inc R)^3+aq*(inc R)^2+ac*inc R+ad=0 ∧
    inc M*otherR^3+aq*otherR^2+ac*otherR+ad=0 ∧
    inc G⁻¹*CycleQ2CubicSheetIntegration.slope (inc M) aq ac (inc R)=1 ∧
    otherInv*CycleQ2CubicSheetIntegration.slope (inc M) aq ac otherR=1 := by
  have root : inc M*(inc R)^3+aq*(inc R)^2+ac*inc R+ad=0 := by
    simpa only [aq,ac,ad,cq,cc,cd,quad,lin,constantTerm,map_add,map_mul,map_pow,map_one,map_zero]
      using congrArg inc root_equation
  have grad : inc G = CycleQ2CubicSheetIntegration.slope (inc M) aq ac (inc R) := by
    simpa only [cq,cc,aq,ac,quad,lin,CycleQ2CubicSheetIntegration.slope,map_mul,map_add,map_pow,map_ofNat]
      using congrArg inc root_gradient.1
  have hb : inc B=3*inc M*inc R+aq := by
    simpa only [cq,aq,quad,map_mul,map_add,map_ofNat] using congrArg inc root_gradient.2
  have inv (g : E) (hg : g ≠ 0) : inc g⁻¹*inc g=1 := by
    rw [← map_mul,inv_mul_cancel₀ hg,map_one]
  have hi : 2*inc M*inc (2*M)⁻¹=1 := by
    simpa only [map_mul,map_ofNat,mul_comm (inc (2*M)⁻¹)] using inv (2*M) (mul_ne_zero (by norm_num) M_ne)
  have hj : inc (G*discriminant)⁻¹*(inc G*inc discriminant)=1 := by
    simpa only [map_mul] using inv (G*discriminant) (mul_ne_zero unramified.1 discriminant_ne)
  have hd : rootD^2=inc discriminant := by
    rw [QuadraticAlgebra.omega_pow_two_eq_add]
    simp [Algebra.smul_def]
  have hΔ : inc discriminant = (inc B)^2-4*inc M*inc G := by
    simp only [discriminant,map_sub,map_mul,map_pow,map_ofNat]
  obtain ⟨hs,ht⟩ := companion_relations (inc M) aq ac ad (inc R) (inc B) (inc G) rootD
    (inc discriminant) (inc (2*M)⁻¹) (inc (G*discriminant)⁻¹) hb grad root hi hj hd hΔ
  exact ⟨root,hs,grad ▸ inv G unramified.1,ht⟩

private theorem scalar_identifications :
    inc (density N R G⁻¹ (2*B) M) = num*jetTwo (inc M) (inc R) (inc G⁻¹) rCurv ∧
    atCompanion rootD = num*jetTwo (inc M) otherR otherInv sCurv := by
  have hb : inc B=3*inc M*inc R+aq := by
    simpa only [cq,aq,quad,map_mul,map_add,map_ofNat] using congrArg inc root_gradient.2
  have hn : inc N=num := by
    simpa only [num,numerator,map_mul,map_pow] using congrArg inc chart_data.2.2.1
  have c₁ : 2*inc B=rCurv := by dsimp only [rCurv,curvature]; linear_combination 2*hb
  have c₂ : 2*(inc B+3*inc M*shift)=sCurv := by
    dsimp only [otherR,sCurv,curvature]; linear_combination 2*hb
  constructor
  · simp only [density,map_add,map_sub,map_mul,map_pow,map_ofNat,hn,c₁,jetTwo]
    ring
  · change density (inc N) otherR otherInv (2*(inc B+3*inc M*shift)) (inc M) = _
    rw [hn,c₂]
    unfold density jetTwo
    ring

private theorem signed_sub {T W : Type} [CommRing T] [AddCommGroup W] [Module T W]
    (n r s : T) (v : W) : (n*r) • (-v) - (n*s) • (-v) = -(n*(r-s)) • v := by
  module

private theorem signed_diff {K T V W : Type} [Field K] [CommRing T] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Module T W] (D : V →ₗ[K] W)
    (β : V) (ω v : W) (x y : T) (hβ : D β=(x-y) • v) (hω : ω=(-x) • v) :
    D (-β)=ω-(-y) • v := by
  rw [map_neg,hβ,hω]
  module

private theorem signed_pair_map {k A S : Type} [Field k] [CommRing A] [CommRing S]
    [Algebra k A] [Algebra k S] (i : A →ₐ[k] S)
    (v : deRhamModule k A 3) (u : deRhamModule k S 3) (p : A) (c n r s : S)
    (hv : deRhamMap i 3 v = -u) (hp : i p=n*r) (hc : c=n*s) :
    deRhamMap i 3 (p • v)-c • deRhamMap i 3 v=-(n*(r-s)) • u := by
  rw [deRhamMap_smul,hv,hp,hc]
  exact signed_sub n r s u

private theorem pair_density : differenceForm = -(num*P₂) • μ := by
  have hvol : deRhamMap extF 3 volume = -μ := by
    rw [chart_volume,map_neg,map_vol]
    rfl
  obtain ⟨hr,hs⟩ := scalar_identifications
  exact signed_pair_map extF volume μ (density N R G⁻¹ (2*B) M) (atCompanion rootD) num _ _ hvol hr hs

/-- Rational two-form cancelling the triple-pole part of the protected sheet difference. -/
def integrationForm : deRhamModule F PairAlgebra 2 :=
  -(primitiveCoefficient num (inc cJ⁻¹) j₁ P₀ P₁ • flux F PairAlgebra (inc ca) (inc cy) (inc cb))

/-- The difference of simple sheet residues left by the rational two-form. -/
def integrationRemainder : deRhamModule F PairAlgebra 3 := -(residualFactor num (inc cJ⁻¹) j₁ j₂*P₀) • μ

section
-- Keep the coordinate values and de Rham operators as atoms during chart specialization.
attribute [local irreducible] deRhamDiff vol flux rootScalar jetZero jetOne jetTwo residualFactor
  primitiveCoefficient transverseFlux CycleQ2ProtectedWeightedResidue.t

theorem integrationForm_diff : deRhamDiff F PairAlgebra 2 integrationForm =
    differenceForm-integrationRemainder := by
  have hδ (c:F) : direction F PairAlgebra (inc ca) (inc cy) (inc cb) (inc (algebraMap F E c))=0 := by
    rw [← IsScalarTower.algebraMap_apply F E PairAlgebra]
    exact (direction F PairAlgebra (inc ca) (inc cy) (inc cb)).map_algebraMap c
  have hj : inc cJ⁻¹*jac (inc ch) (inc ca) (inc cy) (inc cb) = 1 := by
    have hj' := congrArg inc (inv_mul_cancel₀ jac_ne_zero)
    simpa only [cJ,jac,map_mul,map_sub,map_pow,map_one,map_ofNat] using hj'
  obtain ⟨hr,hs,he,ht⟩ := pairs
  have hout := pair_reduction F PairAlgebra (inc ca) (inc cy) (inc cb) (inc ch) (inc cz) (inc M)
    (inc R) otherR (inc G⁻¹) otherInv (inc cJ⁻¹) (hδ _) (hδ _) (hδ _) hr hs he ht hj
  dsimp only at hout
  unfold integrationForm integrationRemainder
  exact signed_diff (deRhamDiff F PairAlgebra 2)
    (primitiveCoefficient num (inc cJ⁻¹) j₁ P₀ P₁ • flux F PairAlgebra (inc ca) (inc cy) (inc cb))
    differenceForm μ (num*P₂) (residualFactor num (inc cJ⁻¹) j₁ j₂*P₀) hout pair_density

end

/-- A primitive for the remaining simple sheet residues completes the certificate. -/
theorem certificate_of_integrationRemainder
    (h : ∃ ξ : deRhamModule F PairAlgebra 2, deRhamDiff F PairAlgebra 2 ξ=integrationRemainder) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  obtain ⟨ξ,hξ⟩ := h
  exact certificate_of_sheet_difference ⟨integrationForm+ξ,by rw [map_add,integrationForm_diff,hξ,sub_add_cancel]⟩

end CycleQ2CubicSheetResidue
#print axioms CycleQ2CubicSheetResidue.integrationForm_diff
#print axioms CycleQ2CubicSheetResidue.certificate_of_integrationRemainder

namespace CycleQ2CubicSheetResidue
open HodgeComputer.CechDeRham
open CycleQ2PencilFiberBoundary (F)
open CycleQ2ProtectedWeightedResidue (E)
open CycleQ2CubicSheetIntegration

private abbrev res := residualFactor num (inc cJ⁻¹) j₁ j₂
private def baseFactor := res * inc (ch*cz*cJ)⁻¹
private abbrev baseFlux := transverseFlux F PairAlgebra (inc ca) (inc cy) (inc cb) (inc ch)

/-- The sheet difference multiplied by a base two-form gives the second correction. -/
def transverseForm : deRhamModule F PairAlgebra 2 :=
  ((inc R-otherR)*baseFactor) • baseFlux

/-- The residual after the second correction has no inverse cubic derivative.
Its only sheet-dependent factor is the difference of the two roots. -/
def rootRemainder : deRhamModule F PairAlgebra 3 :=
  -((inc R-otherR) • deRhamDiff F PairAlgebra 2 (baseFactor • baseFlux))

theorem transverseForm_diff : deRhamDiff F PairAlgebra 2 transverseForm =
    integrationRemainder-rootRemainder := by
  have hδ (c:F) : transverseDirection F PairAlgebra (inc ca) (inc cy) (inc cb) (inc ch)
      (inc (algebraMap F E c))=0 := by
    rw [← IsScalarTower.algebraMap_apply F E PairAlgebra]
    exact (transverseDirection F PairAlgebra (inc ca) (inc cy) (inc cb) (inc ch)).map_algebraMap c
  have hh : ch ≠ 0 := (map_ne_zero _).mpr ((map_ne_zero _).mpr (by norm_num : (1/2:ℂ) ≠ 0))
  have hz : cz ≠ 0 := (map_ne_zero _).mpr parameter_ne
  have hl : baseFactor*(inc ch*inc cz*jac (inc ch) (inc ca) (inc cy) (inc cb))=res := by
    have hinv := congrArg inc (inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero hh hz) jac_ne_zero))
    have hinv' : inc (ch*cz*cJ)⁻¹*(inc ch*inc cz*jac (inc ch) (inc ca) (inc cy) (inc cb))=1 := by
      simpa only [map_mul,map_one,cJ,jac,map_sub,map_pow,map_ofNat] using hinv
    change (res*inc (ch*cz*cJ)⁻¹)*_=res
    rw [mul_assoc,hinv',mul_one]
  obtain ⟨hr,hs,he,ht⟩ := pairs
  have hout := transverse_reduction F PairAlgebra (inc ca) (inc cy) (inc cb) (inc ch) (inc cz)
    (inc M) (inc R) otherR (inc G⁻¹) otherInv baseFactor res (hδ _) (hδ _) (hδ _) hr hs he ht hl
  unfold rootRemainder
  rw [sub_neg_eq_add]
  exact hout

/-- An explicit rational two-form for the cubic sheet difference modulo a
base three-form multiplied by the difference of the roots. -/
def reducedSheetForm := integrationForm+transverseForm

theorem reducedSheetForm_diff : deRhamDiff F PairAlgebra 2 reducedSheetForm =
    differenceForm-rootRemainder := by
  unfold reducedSheetForm
  rw [map_add,integrationForm_diff,transverseForm_diff]
  abel

theorem sheet_exact_iff_rootRemainder_exact :
    (∃ η : deRhamModule F PairAlgebra 2, deRhamDiff F PairAlgebra 2 η = differenceForm) ↔
      ∃ ξ : deRhamModule F PairAlgebra 2, deRhamDiff F PairAlgebra 2 ξ = rootRemainder := by
  constructor
  · rintro ⟨η,hη⟩
    refine ⟨η-reducedSheetForm, ?_⟩
    rw [map_sub,hη,reducedSheetForm_diff]
    abel
  · rintro ⟨ξ,hξ⟩
    exact ⟨reducedSheetForm+ξ, by rw [map_add,reducedSheetForm_diff,hξ,sub_add_cancel]⟩

/-- A primitive of the remaining root difference times a base three-form
suffices for the protected certificate. -/
theorem certificate_of_rootRemainder
    (h : ∃ ξ : deRhamModule F PairAlgebra 2, deRhamDiff F PairAlgebra 2 ξ=rootRemainder) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  exact certificate_of_sheet_difference (sheet_exact_iff_rootRemainder_exact.mpr h)

end CycleQ2CubicSheetResidue
#print axioms CycleQ2CubicSheetResidue.reducedSheetForm_diff
#print axioms CycleQ2CubicSheetResidue.certificate_of_rootRemainder

namespace CycleQ2CubicSheetResidue
open HodgeComputer.CechDeRham
open CycleQ2PencilFiberBoundary (F)
open CycleQ2ProtectedWeightedResidue (E)
open CycleQ2CubicSheetIntegration

section
-- Keep the coordinate values and de Rham operators as atoms during chart specialization.
attribute [local irreducible] deRhamDiff vol flux rootScalar jetZero jetOne jetTwo residualFactor
  primitiveCoefficient transverseFlux CycleQ2ProtectedWeightedResidue.t

/-- The two-form leaves the root difference times an explicit rational
function of the projection coordinates times the coordinate volume. -/
theorem rootRemainder_scalar : rootRemainder =
    ((inc R-otherR)*rootScalar (inc ch) (inc ca) (inc cy) (inc cb) (inc cJ⁻¹)) • μ := by
  have hc : ch ≠ 0 := (map_ne_zero _).mpr ((map_ne_zero _).mpr (by norm_num : (1/2:ℂ) ≠ 0))
  have hz : cz ≠ 0 := (map_ne_zero _).mpr parameter_ne
  have hh : (2:PairAlgebra)*inc ch=1 := by
    have hhalf : (2:ℂ)*(1/2)=1 := by norm_num
    simpa only [ch,map_mul,map_one,map_ofNat] using
      congrArg inc (congrArg (algebraMap F E) (congrArg (algebraMap ℂ F) hhalf))
  have hj : inc cJ⁻¹*jac (inc ch) (inc ca) (inc cy) (inc cb)=1 := by
    simpa only [cJ,jac,map_mul,map_sub,map_pow,map_one,map_ofNat] using
      congrArg inc (inv_mul_cancel₀ jac_ne_zero)
  have hl : inc (ch*cz*cJ)⁻¹*(inc ch*inc cz*jac (inc ch) (inc ca) (inc cy) (inc cb))=1 := by
    simpa only [cJ,jac,map_mul,map_sub,map_pow,map_one,map_ofNat] using
      congrArg inc (inv_mul_cancel₀ (mul_ne_zero (mul_ne_zero hc hz) jac_ne_zero))
  unfold rootRemainder
  exact chart_root_scalar F PairAlgebra (inc ca) (inc cy) (inc cb) (inc ch) (inc cz)
    (inc cJ⁻¹) (inc (ch*cz*cJ)⁻¹) (inc R) otherR hh hj hl
    ⟨algebraMap ℂ F (1/2),(IsScalarTower.algebraMap_apply F E PairAlgebra _).symm⟩

end

end CycleQ2CubicSheetResidue
#print axioms CycleQ2CubicSheetResidue.rootRemainder_scalar
end

namespace CycleQ2CubicSheetResidue
open MvPolynomial HodgeComputer.CechDeRham
open CycleQ2PencilFiberBoundary (F)
open CycleQ2ProtectedWeightedResidue (E)
open CycleQ2ProtectedPencilSmooth (parameter)
open CycleQ2ProtectedPencilQuotient (equation)
open CycleQ2ProtectedPencilVertex (value homogeneousCoords)
open CycleQ2CubicSheetIntegration
open CycleQ2CubicTranslation (chartJac vPoly speed speed_formula velocity)

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 2000000
set_option maxRecDepth 2000

private abbrev halfF := algebraMap ℂ F (1/2)
private abbrev kF := halfF*parameter
private abbrev coordsE : Fin 3 → E := ![ca,cy,cb]
private abbrev coordsP : Fin 3 → PairAlgebra := ![inc ca,inc cy,inc cb]
private abbrev speedPoly := speed F kF lead halfF
private abbrev speedE : E := aeval coordsE speedPoly
private abbrev residualPoly : CycleQ2CubicTranslation.Poly F :=
  rootNumerator (C halfF) (X 0) (X 1) (X 2)

private theorem speed_ne_zero : speedE ≠ 0 := by
  let L := AlgebraicClosure F
  let i := algebraMap F L
  have hn : 2+lead+kF ≠ 0 := by
    intro hz
    apply CycleQ2ProtectedPencilSmooth.parameter_transcendental
    refine ⟨(1+1)+(1+Polynomial.X^6)+Polynomial.C (1/2)*Polynomial.X,?_,?_⟩
    · intro he
      have e := congrArg (Polynomial.eval (0:ℂ)) he
      norm_num at e
    · simp only [map_add,map_mul,map_pow,map_one,Polynomial.aeval_C,Polynomial.aeval_X]
      unfold lead kF at hz
      convert hz using 1
      ring
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (-i (2+lead+kF)) (by decide : 0<6)
  have hb' : b ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 6≠0)] at hb
    exact (map_ne_zero i).mpr hn (by linear_combination hb)
  let ev := eval₂Hom i ![1,0,1,b,1]
  have hf : ev f=0 := by
    simp [ev,f,equation,hb,lead,kF,halfF,i,map_ofNat]
    ring
  let ix : Fin 3 → Fin 5 := ![1,2,3]
  let p : Poly := rename ix speedPoly
  have hs : value p=speedE := by
    change aeval homogeneousCoords (rename ix speedPoly)=aeval coordsE speedPoly
    rw [aeval_rename]
    have e : homogeneousCoords ∘ ix=coordsE := by funext j; fin_cases j <;> rfl
    rw [e]
  intro hz
  have he := CycleQ2ProtectedPencilSpecialization.vanishes_on_chart ev (by simp [ev])
    (by simp [ev]) hf p (hs.trans hz)
  have hv : ev p=192*i halfF*i kF*b^6 := by
    change eval₂Hom i _ (rename ix speedPoly)=_
    rw [eval₂Hom_rename]
    have e : (![1,0,1,b,1] : Fin 5 → L) ∘ ix=![0,1,b] := by funext j; fin_cases j <;> rfl
    rw [e]
    simp [speedPoly,speed_formula,vPoly,velocity,jac,yPartial,map_ofNat]
    ring
  have hhalf : halfF ≠ 0 := (map_ne_zero _).mpr (by norm_num)
  rw [hv] at he
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((map_ne_zero i).mpr hhalf))
    ((map_ne_zero i).mpr (mul_ne_zero hhalf parameter_ne))) (pow_ne_zero _ hb')) he

private theorem eval_inc (B : CycleQ2CubicTranslation.Poly F) :
    inc (aeval coordsE B)=aeval coordsP B := by
  change (IsScalarTower.toAlgHom F E PairAlgebra) (aeval coordsE B)=_
  rw [comp_aeval_apply]
  have e : (fun i => (IsScalarTower.toAlgHom F E PairAlgebra) (coordsE i))=coordsP := by
    funext j; fin_cases j <;> rfl
  rw [e]

/-- Rational two-form obtained by translating all three cubic roots. -/
def translationCorrection : deRhamModule F PairAlgebra 2 :=
  CycleQ2CubicTranslation.translationForm F PairAlgebra coordsP kF lead halfF residualPoly
    (inc cJ⁻¹) (inc speedE⁻¹) (inc R-otherR)

/-- Residual three-form after translating the three roots. -/
def translationRemainder : deRhamModule F PairAlgebra 3 :=
  CycleQ2CubicTranslation.lastTerm F PairAlgebra coordsP kF lead halfF residualPoly
    (inc cJ⁻¹) (inc speedE⁻¹) (inc R-otherR)

theorem translationCorrection_diff :
    deRhamDiff F PairAlgebra 2 translationCorrection=rootRemainder-translationRemainder := by
  let j := inc cJ⁻¹
  have hs : inc speedE⁻¹ * aeval coordsP speedPoly=1 := by
    rw [←eval_inc,←map_mul,inv_mul_cancel₀ speed_ne_zero,map_one]
  have hhalf : algebraMap F PairAlgebra halfF=inc ch := IsScalarTower.algebraMap_apply F E PairAlgebra _
  have hk : algebraMap F PairAlgebra kF=inc ch*inc cz := by
    rw [map_mul,hhalf,IsScalarTower.algebraMap_apply F E PairAlgebra parameter]
  have hm : algebraMap F PairAlgebra lead=inc M := IsScalarTower.algebraMap_apply F E PairAlgebra _
  have hJ : aeval coordsP (chartJac F halfF)=jac (inc ch) (inc ca) (inc cy) (inc cb) := by
    simp only [chartJac,jac,map_sub,map_mul,map_pow,map_ofNat,aeval_C,aeval_X,hhalf]
    rfl
  have hj' : j*jac (inc ch) (inc ca) (inc cy) (inc cb)=1 := by
    simpa only [j,cJ,jac,map_mul,map_sub,map_pow,map_one,map_ofNat] using
      congrArg inc (inv_mul_cancel₀ jac_ne_zero)
  have hj : j*aeval coordsP (chartJac F halfF)=1 := hJ ▸ hj'
  obtain ⟨hr,ht,her,het⟩ := pairs
  have hρ := CycleQ2CubicTranslation.invariant_difference F PairAlgebra coordsP kF lead halfF
    (inc R) otherR (inc G⁻¹) otherInv
    (by rw [hm,hk,hhalf]; exact hr)
    (by rw [hm,hk,hhalf]; exact ht)
    (by rw [hm,hk]; exact her)
    (by rw [hm,hk]; exact het)
  have hp : aeval coordsP residualPoly=rootNumerator (inc ch) (inc ca) (inc cy) (inc cb) := by
    change (aeval coordsP).toRingHom (rootNumerator _ _ _ _)=_
    rw [map_rootNumerator]
    change rootNumerator (aeval coordsP (C halfF)) (aeval coordsP (X 0)) (aeval coordsP (X 1)) (aeval coordsP (X 2))=_
    rw [aeval_C,hhalf,aeval_X,aeval_X,aeval_X]
    rfl
  have hbase : rootRemainder=CycleQ2CubicTranslation.firstTerm F PairAlgebra coordsP
      residualPoly j (inc R-otherR) := by
    have baseEq := rootNumerator_spec (inc ch) (inc ca) (inc cy) (inc cb) j hj'
    have eq : rootScalar (inc ch) (inc ca) (inc cy) (inc cb) j=aeval coordsP residualPoly*j^6 :=
      baseEq.trans (congrArg (fun u : PairAlgebra => u*j^6) hp.symm)
    exact rootRemainder_scalar.trans (congrArg (fun u : PairAlgebra => ((inc R-otherR)*u) • μ) eq)
  have result : deRhamDiff F PairAlgebra 2 translationCorrection =
      CycleQ2CubicTranslation.firstTerm F PairAlgebra coordsP residualPoly j (inc R-otherR)-translationRemainder :=
    CycleQ2CubicTranslation.translation_parts F PairAlgebra coordsP kF lead halfF residualPoly j
      (inc speedE⁻¹) (inc R-otherR) hj hs hρ
  exact result.trans (congrArg (fun v : deRhamModule F PairAlgebra 3 => v-translationRemainder) hbase.symm)

theorem certificate_of_translationRemainder (h : ∃ ξ : deRhamModule F PairAlgebra 2,
    deRhamDiff F PairAlgebra 2 ξ=translationRemainder) :
    HodgeComputer.HasCertificate HodgeSubmission.F HodgeSubmission.q HodgeSubmission.A := by
  obtain ⟨ξ,hξ⟩ := h
  exact certificate_of_rootRemainder
    ⟨translationCorrection+ξ, by rw [map_add,translationCorrection_diff,hξ,sub_add_cancel]⟩

end CycleQ2CubicSheetResidue
#print axioms CycleQ2CubicSheetResidue.translationCorrection_diff
#print axioms CycleQ2CubicSheetResidue.certificate_of_translationRemainder
