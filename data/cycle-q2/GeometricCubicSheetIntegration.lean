import Proposal.GeometricProtectedPencilAtlas

/-! Two integrations by parts on the protected cubic. The first vector field fixes
the linear and quadratic coefficients. The second fixes the linear and constant
coefficients and removes the inverse cubic derivatives from the remainder. -/
noncomputable section
namespace CycleQ2CubicSheetIntegration
open HodgeComputer.CechDeRham KaehlerDifferential

section Exterior
variable (F S : Type) [Field F] [CommRing S] [Algebra F S]

def plane (y b : S) : deRhamModule F S 2 :=
  exteriorPower.ιMulti S 2 ![D F S y,D F S b]

def vol (a y b : S) : deRhamModule F S 3 :=
  exteriorPower.ιMulti S 3 ![D F S a,D F S y,D F S b]

private def wedgeTail (y b : S) : Ω[S⁄F] →ₗ[S] deRhamModule F S 3 where
  toFun m := exteriorPower.ιMulti S 3 ![m,D F S y,D F S b]
  map_add' m n := (exteriorPower.ιMulti S 3).map_vecCons_add ![D F S y,D F S b] m n
  map_smul' c m := (exteriorPower.ιMulti S 3).map_vecCons_smul ![D F S y,D F S b] c m

def along (y b : S) := (wedgeTail F S y b).compDer (D F S)

theorem diff_plane (y b h : S) :
    deRhamDiff F S 2 (h • plane F S y b) = along F S y b h := by
  apply Subtype.ext
  change deRhamTotalDiff F S (h • ExteriorAlgebra.ιMulti S 2 ![D F S y,D F S b]) =
    ExteriorAlgebra.ιMulti S 3 ![D F S h,D F S y,D F S b]
  simp [ExteriorAlgebra.ιMulti_apply, Algebra.smul_def, deRhamTotalDiff_mul,
    deRhamTotalDiff_algebraMap, deRhamTotalDiff_ι_D, Matrix.vecTail]

theorem cycle_vol (a y b : S) : vol F S b a y = vol F S a y b := by
  let E := exteriorPower.ιMulti S 3 (M:=Ω[S⁄F])
  let t := ![D F S a,D F S y,D F S b]
  have h : ![D F S b,D F S a,D F S y] = (t ∘ Equiv.swap (1:Fin 3) 2) ∘ Equiv.swap 0 1 := by
    funext j; fin_cases j <;> rfl
  change E _ = E t
  rw [h,E.map_swap _ (by decide : (0:Fin 3)≠1),E.map_swap _ (by decide : (1:Fin 3)≠2),neg_neg]

/-- The two-form obtained by contracting da ∧ dy ∧ db with a ∂a − 3b ∂b. -/
def flux (a y b : S) := a • plane F S y b - (3*b) • plane F S a y

def direction (a y b : S) :
    Derivation F S (deRhamModule F S 3) :=
  a • along F S y b - (3*b) • along F S a y

theorem diagonal (x y : S) : along F S x y x = 0 ∧ along F S x y y = 0 := by
  constructor
  · exact (exteriorPower.ιMulti S 3).map_eq_zero_of_eq ![D F S x,D F S x,D F S y]
      (i:=0) (j:=1) rfl (by decide)
  · exact (exteriorPower.ιMulti S 3).map_eq_zero_of_eq ![D F S y,D F S x,D F S y]
      (i:=0) (j:=2) rfl (by decide)

theorem direction_coords (a y b : S) :
    let V := direction F S a y b
    let μ := vol F S a y b
    V a = a • μ ∧ V y = 0 ∧ V b = (-3*b) • μ := by
  have ha : along F S y b a = vol F S a y b := rfl
  have hb : along F S a y b = vol F S a y b := cycle_vol F S a y b
  simp [direction,ha,hb,(diagonal F S a y).1,(diagonal F S a y).2,
    (diagonal F S y b).1,(diagonal F S y b).2]
  module

theorem diff_flux (a y b h : S) :
    deRhamDiff F S 2 (h • flux F S a y b) =
      direction F S a y b h - (2*h) • vol F S a y b := by
  have ha : along F S y b a = vol F S a y b := rfl
  have hb : along F S a y b = vol F S a y b := cycle_vol F S a y b
  have h3 : along F S a y (3:S) = 0 := (along F S a y).map_natCast 3
  simp only [flux,smul_sub,smul_smul,map_sub,diff_plane,Derivation.leibniz,ha,hb,h3,smul_zero,
    add_zero,direction,sub_apply,smul_apply]
  module
end Exterior
end CycleQ2CubicSheetIntegration
#print axioms CycleQ2CubicSheetIntegration.diff_flux

namespace CycleQ2CubicSheetIntegration

section Jets
variable {k S U : Type} [Field k] [CommRing S] [Algebra k S]
  [AddCommGroup U] [Module S U] [Module k U]
variable (δ : Derivation k S U) (μ : U)

def jetZero (r e : S) := r^2*e
def jetOne (r e g₂ : S) := 2*r*e^2-r^2*g₂*e^3
def jetTwo (m r e g₂ : S) :=
  2*e^3-6*r*g₂*e^4+r^2*(3*g₂^2*e^5-6*m*e^4)

theorem inverse_derivative {x t j : S} (ht : t*x=1) (hx : δ x=j • μ) :
    δ t=(-t^2*j) • μ := by
  have hraw : t • δ x + x • δ t = 0 :=
    (δ.leibniz t x).symm.trans ((congrArg δ ht).trans δ.map_one_eq_zero)
  have he : (t*(t*j)) • μ + δ t = 0 := by
    simpa only [hx,smul_add,smul_smul,ht,one_smul,smul_zero] using congrArg (fun v : U => t • v) hraw
  rw [eq_neg_of_add_eq_zero_right he]
  module

theorem implicit_derivative {m q c d r e J : S}
    (hm : δ m=0) (hq : δ q=0) (hc : δ c=0) (hd : δ d=J • μ)
    (hf : m*r^3+q*r^2+c*r+d=0) (he : e*(3*m*r^2+2*q*r+c)=1) :
    δ r = (-J*e) • μ := by
  have h := congrArg δ hf
  simp only [map_add,map_zero,Derivation.leibniz,Derivation.leibniz_pow,hm,hq,hc,hd,smul_zero,add_zero] at h
  have h' : (3*m*r^2+2*q*r+c) • δ r + J • μ = 0 := by
    convert h using 1; module
  have hh := congrArg (fun v : U => e • v) h'
  simp only [smul_add,smul_smul,he,one_smul,smul_zero] at hh
  rw [eq_neg_of_add_eq_zero_left hh]
  module

/-- Differentiation with the quadratic and linear cubic coefficients fixed. -/
theorem root_jets {m r e g₂ J : S}
    (hr : δ r=(-J*e) • μ) (he : δ e=(J*e^3*g₂) • μ)
    (hg₂ : δ g₂=(-6*m*J*e) • μ) :
    δ (jetZero r e)=(-J*jetOne r e g₂) • μ ∧
    δ (jetOne r e g₂)=(-J*jetTwo m r e g₂) • μ := by
  have h2 : δ (2:S) = 0 := δ.map_natCast 2
  constructor <;>
    simp only [jetZero,jetOne,jetTwo,map_sub,Derivation.leibniz,Derivation.leibniz_pow,
      h2,hr,he,hg₂,smul_zero,add_zero] <;> module

def firstFactor (n j : S) := n*j
def secondFactor (n j v : S) := n*(-6*j^2-v*j^3)
def residualFactor (n j v w : S) := n*(36*j^2+(18*v-w)*j^3+3*v^2*j^4)

theorem factor_jets {n j v w : S} (hn : δ n=(-4*n) • μ) (hj : δ j=(-j^2*v) • μ)
    (hv : δ v=w • μ) :
    δ (firstFactor n j)=(n*(-4*j-v*j^2)) • μ ∧
    δ (secondFactor n j v)=(residualFactor n j v w+2*secondFactor n j v) • μ := by
  have h6 : δ (6:S) = 0 := δ.map_natCast 6
  constructor <;>
    simp only [firstFactor,secondFactor,residualFactor,map_sub,map_neg,
      Derivation.leibniz,Derivation.leibniz_pow,h6,hn,hj,hv,neg_zero,smul_zero,add_zero] <;> module

def primitiveCoefficient (n j v L₀ L₁ : S) := -firstFactor n j*L₁-secondFactor n j v*L₀

theorem reduce_jets {n J j v w L₀ L₁ L₂ : S}
    (hJ : j*J=1) (hn : δ n=(-4*n) • μ) (hj : δ j=(-j^2*v) • μ) (hv : δ v=w • μ)
    (h₀ : δ L₀=(-J*L₁) • μ) (h₁ : δ L₁=(-J*L₂) • μ) :
    δ (primitiveCoefficient n j v L₀ L₁) - (2*primitiveCoefficient n j v L₀ L₁) • μ =
      (n*L₂-residualFactor n j v w*L₀) • μ := by
  obtain ⟨hA,hT⟩ := factor_jets δ μ hn hj hv
  let A := firstFactor n j
  let T := secondFactor n j v
  let P := n*(-4*j-v*j^2)
  let R := residualFactor n j v w
  calc
    _ = ( -A*(-J*L₂)-P*L₁ - (T*(-J*L₁)+(R+2*T)*L₀) -
        2*(-A*L₁-T*L₀)) • μ := by
      simp only [primitiveCoefficient,map_sub,map_neg,Derivation.leibniz,h₀,h₁,hA,hT]
      dsimp only [A,T,P,R]
      module
    _ = _ := by
      congr 1
      dsimp only [A,T,P,R,firstFactor,secondFactor]
      linear_combination (n*L₂-n*(6*j+v*j^2)*L₁)*hJ

end Jets
end CycleQ2CubicSheetIntegration

namespace CycleQ2CubicSheetIntegration
open HodgeComputer.CechDeRham
section Model
variable {S : Type} [CommRing S]

def quad (h z y : S) := h*z*y
def lin (h z a b : S) := h*z*a^3*b
def constantTerm (h a y b : S) := 1+a^6+y^6+b^6+h*a*y*b
def numerator (z a y b : S) := z*a^2*y^2*b^2
def jac (h a y b : S) := 6*a^6-18*b^6-2*h*a*y*b
def jacOne (h a y b : S) := 36*a^6+324*b^6+4*h*a*y*b
def jacTwo (h a y b : S) := 216*a^6-5832*b^6-8*h*a*y*b

def slope (m q c r : S) := 3*m*r^2+2*q*r+c
def curvature (m q r : S) := 6*m*r+2*q

/-- Relations for the displacement u to the other root. The two inverse factors
come from the base field, so no field structure on the quadratic algebra is needed. -/
theorem companion_relations (m q c C r B G d Δ i j : S)
    (hb : B=3*m*r+q) (hg : G=slope m q c r)
    (hf : m*r^3+q*r^2+c*r+C=0) (hi : 2*m*i=1) (hj : j*(G*Δ)=1)
    (hd : d^2=Δ) (hΔ : Δ=B^2-4*m*G) :
    let u := i*(-B+d)
    let v := i*(-B-d)
    m*(r+u)^3+q*(r+u)^2+c*(r+u)+C=0 ∧
      (m*j*v*d)*slope m q c (r+u)=1 := by
  let u := i*(-B+d)
  let v := i*(-B-d)
  have hs : m*(u+v) = -B := by dsimp [u,v]; linear_combination -B*hi
  have hdiff : m*(u-v) = d := by dsimp [u,v]; linear_combination d*hi
  have hprod : m*u*v=G := by
    dsimp [u,v]
    linear_combination -m*i^2*hd-m*i^2*hΔ+G*(2*m*i+1)*hi
  have hquad : G+B*u+m*u^2=0 := by linear_combination u*hs-hprod
  have he : slope m q c (r+u) = u*d := by
    dsimp only [slope] at hg ⊢
    linear_combination -hg-2*u*hb+2*u*hs-hprod+u*hdiff
  constructor
  · change m*(r+u)^3+q*(r+u)^2+c*(r+u)+C=0
    dsimp only [slope] at hg
    linear_combination hf+u*hquad-u*hg-u^2*hb
  · change (m*j*v*d)*slope m q c (r+u)=1
    rw [he,show m*j*v*d*(u*d)=j*(m*u*v)*d^2 by ring,hprod,hd]
    linear_combination hj

end Model

section Exterior
variable (F S : Type) [Field F] [CommRing S] [Algebra F S]
variable (a y b h z m : S)
local notation "δ" => direction F S a y b
local notation "μ" => vol F S a y b
local notation "J" => jac h a y b

private theorem base_jets (hh : δ h=0) (hz : δ z=0) :
    δ (quad h z y)=0 ∧ δ (lin h z a b)=0 ∧ δ (constantTerm h a y b)=J • μ ∧
    δ (numerator z a y b)=(-4*numerator z a y b) • μ ∧
    δ J=(jacOne h a y b) • μ ∧ δ (jacOne h a y b)=(jacTwo h a y b) • μ := by
  obtain ⟨ha,hy,hb⟩ := direction_coords F S a y b
  have n2 : δ (2:S) = 0 := (direction F S a y b).map_natCast 2
  have n4 : δ (4:S) = 0 := (direction F S a y b).map_natCast 4
  have n6 : δ (6:S) = 0 := (direction F S a y b).map_natCast 6
  have n18 : δ (18:S) = 0 := (direction F S a y b).map_natCast 18
  have n36 : δ (36:S) = 0 := (direction F S a y b).map_natCast 36
  have n324 : δ (324:S) = 0 := (direction F S a y b).map_natCast 324
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [quad,lin,constantTerm,numerator,jac,jacOne,jacTwo,map_sub,map_add,
      Derivation.leibniz,Derivation.leibniz_pow,(direction F S a y b).map_one_eq_zero,hh,hz,ha,hy,hb,
      n2,n4,n6,n18,n36,n324,smul_zero,zero_add,add_zero] <;> module

private theorem derivatives_at (r e : S) (hm : δ m=0)
    (hq : δ (quad h z y)=0) (hc : δ (lin h z a b)=0) (hd : δ (constantTerm h a y b)=J • μ)
    (hf : m*r^3+quad h z y*r^2+lin h z a b*r+constantTerm h a y b=0)
    (hi : e*slope m (quad h z y) (lin h z a b) r=1) :
    let g₂ := curvature m (quad h z y) r
    δ (jetZero r e)=(-J*jetOne r e g₂) • μ ∧ δ (jetOne r e g₂)=(-J*jetTwo m r e g₂) • μ := by
  have hr := implicit_derivative δ μ hm hq hc hd hf hi
  have n2 : δ (2:S)=0 := (direction F S a y b).map_natCast 2
  have n3 : δ (3:S)=0 := (direction F S a y b).map_natCast 3
  have n6 : δ (6:S)=0 := (direction F S a y b).map_natCast 6
  have hg : δ (slope m (quad h z y) (lin h z a b) r) =
      (-J*e*curvature m (quad h z y) r) • μ := by
    simp only [slope,curvature,map_add,Derivation.leibniz,Derivation.leibniz_pow,
      hm,hq,hc,n2,n3,hr,smul_zero,add_zero]
    module
  apply root_jets δ μ hr
  · rw [inverse_derivative δ μ hi hg]
    congr 1
    ring
  · simp only [curvature,map_add,Derivation.leibniz,n6,n2,hr,hm,hq,smul_zero,add_zero]
    module

/-- The explicit integration-by-parts two-form reduces both triple poles to the
difference of simple poles. -/
theorem pair_reduction (r s e t j : S) (hh : δ h=0) (hz : δ z=0) (hm : δ m=0)
    (hr : m*r^3+quad h z y*r^2+lin h z a b*r+constantTerm h a y b=0)
    (hs : m*s^3+quad h z y*s^2+lin h z a b*s+constantTerm h a y b=0)
    (he : e*slope m (quad h z y) (lin h z a b) r=1)
    (ht : t*slope m (quad h z y) (lin h z a b) s=1) (hj : j*J=1) :
    let n := numerator z a y b
    let r₂ := curvature m (quad h z y) r
    let s₂ := curvature m (quad h z y) s
    let P := jetZero r e-jetZero s t
    let Q := jetOne r e r₂-jetOne s t s₂
    deRhamDiff F S 2 (primitiveCoefficient n j (jacOne h a y b) P Q • flux F S a y b) =
      (n*(jetTwo m r e r₂-jetTwo m s t s₂)-residualFactor n j (jacOne h a y b)
        (jacTwo h a y b)*P) • μ := by
  obtain ⟨hq,hc,hd,hn,hv,hw⟩ := base_jets F S a y b h z hh hz
  obtain ⟨hr₀,hr₁⟩ := derivatives_at F S a y b h z m r e hm hq hc hd hr he
  obtain ⟨hs₀,hs₁⟩ := derivatives_at F S a y b h z m s t hm hq hc hd hs ht
  dsimp only
  rw [diff_flux]
  apply reduce_jets δ μ hj hn (inverse_derivative δ μ hj hv) hw
  · rw [map_sub,hr₀,hs₀]; module
  · rw [map_sub,hr₁,hs₁]; module
end Exterior
end CycleQ2CubicSheetIntegration
#print axioms CycleQ2CubicSheetIntegration.pair_reduction

namespace CycleQ2CubicSheetIntegration
open HodgeComputer.CechDeRham KaehlerDifferential
theorem map_vol {k A S : Type} [Field k] [CommRing A] [CommRing S] [Algebra k A] [Algebra k S]
    (i : A →ₐ[k] S) (a y b : A) :
    deRhamMap i 3 (vol k A a y b) = vol k S (i a) (i y) (i b) := by
  apply Subtype.ext
  change deRhamAlgMap i (ExteriorAlgebra.ιMulti A 3 _) = ExteriorAlgebra.ιMulti S 3 _
  simp [ExteriorAlgebra.ιMulti_apply,Matrix.vecTail,deRhamAlgMap_ι,kaehlerMap_D]
end CycleQ2CubicSheetIntegration

namespace CycleQ2CubicSheetIntegration
open HodgeComputer.CechDeRham KaehlerDifferential
section QuadraticCoefficient
variable (F S : Type) [Field F] [CommRing S] [Algebra F S]
variable (a y b h z m : S)
local notation "J" => jac h a y b
local notation "μ" => vol F S a y b

def yPartial {S : Type} [CommRing S] (h a y b : S) := 6*y^5+h*a*b

/-- Contraction with the vector field fixing the linear and constant coefficients of the cubic. -/
def transverseFlux (a y b h : S) :=
  (-jac h a y b) • plane F S a b - yPartial h a y b • flux F S a y b

def transverseDirection (a y b h : S) : Derivation F S (deRhamModule F S 3) :=
  (-jac h a y b) • along F S a b - yPartial h a y b • direction F S a y b

local notation "W" => transverseDirection F S a y b h

private theorem transverse_product (f l : S) :
    deRhamDiff F S 2 ((f*l) • transverseFlux F S a y b h) =
      f • deRhamDiff F S 2 (l • transverseFlux F S a y b h) + l • W f := by
  simp only [transverseFlux,transverseDirection,smul_sub,smul_smul,map_sub,diff_plane,diff_flux,
    Derivation.leibniz,sub_apply,smul_apply]
  module

theorem along_middle : along F S a b y = -μ := by
  let t := ![D F S a,D F S y,D F S b]
  have ht : ![D F S y,D F S a,D F S b] = t ∘ Equiv.swap (0:Fin 3) 1 := by
    funext i; fin_cases i <;> rfl
  change (exteriorPower.ιMulti S 3) ![D F S y,D F S a,D F S b] = -(exteriorPower.ιMulti S 3) t
  rw [ht,(exteriorPower.ιMulti S 3).map_swap t (by decide : (0:Fin 3)≠1)]

private theorem transverse_coords :
    W a=(-yPartial h a y b*a) • μ ∧ W y=J • μ ∧ W b=(3*yPartial h a y b*b) • μ := by
  obtain ⟨ha,hy,hb⟩ := direction_coords F S a y b
  have hy' := along_middle F S a y b
  simp only [transverseDirection,sub_apply,smul_apply,(diagonal F S a b).1,
    (diagonal F S a b).2,hy',ha,hy,hb,smul_zero,smul_neg,neg_smul,neg_neg,sub_zero]
  exact ⟨by module, trivial, by module⟩

private theorem transverse_coeffs (hh : W h=0) (hz : W z=0) :
    W (quad h z y)=(h*z*J) • μ ∧ W (lin h z a b)=0 ∧ W (constantTerm h a y b)=0 := by
  obtain ⟨ha,hy,hb⟩ := transverse_coords F S a y b h
  refine ⟨?_,?_,?_⟩ <;>
    simp only [quad,lin,constantTerm,map_add,Derivation.leibniz,Derivation.leibniz_pow,
      (transverseDirection F S a y b h).map_one_eq_zero,ha,hy,hb,hh,hz,smul_zero,add_zero,jac,yPartial] <;> module

private theorem transverse_root (r e : S) (hh : W h=0) (hz : W z=0) (hm : W m=0)
    (hf : m*r^3+quad h z y*r^2+lin h z a b*r+constantTerm h a y b=0)
    (hi : e*slope m (quad h z y) (lin h z a b) r=1) :
    W r = (-(h*z*J)*jetZero r e) • μ := by
  obtain ⟨hq,hc,hd⟩ := transverse_coeffs F S a y b h z hh hz
  have eqn := congrArg (transverseDirection F S a y b h) hf
  simp only [map_add,map_zero,Derivation.leibniz,Derivation.leibniz_pow,hm,hq,hc,hd,smul_zero,add_zero] at eqn
  have he : slope m (quad h z y) (lin h z a b) r • W r + (h*z*J*r^2) • μ = 0 := by
    dsimp only [slope]
    convert eqn using 1; module
  have he' := congrArg (fun x : deRhamModule F S 3 => e • x) he
  simp only [smul_add,smul_smul,hi,one_smul,smul_zero] at he'
  rw [eq_neg_of_add_eq_zero_left he']
  dsimp only [jetZero]
  module

/-- A second rational two-form removes the remaining inverse root derivatives.
The residual is the root difference times the derivative of a base two-form. -/
theorem transverse_reduction (r s e t l R : S) (hh : W h=0) (hz : W z=0) (hm : W m=0)
    (hr : m*r^3+quad h z y*r^2+lin h z a b*r+constantTerm h a y b=0)
    (hs : m*s^3+quad h z y*s^2+lin h z a b*s+constantTerm h a y b=0)
    (he : e*slope m (quad h z y) (lin h z a b) r=1)
    (ht : t*slope m (quad h z y) (lin h z a b) s=1) (hl : l*(h*z*J)=R) :
    deRhamDiff F S 2 (((r-s)*l) • transverseFlux F S a y b h) =
      -(R*(jetZero r e-jetZero s t)) • μ +
      (r-s) • deRhamDiff F S 2 (l • transverseFlux F S a y b h) := by
  rw [transverse_product,map_sub,transverse_root F S a y b h z m r e hh hz hm hr he,
    transverse_root F S a y b h z m s t hh hz hm hs ht,←hl]
  module

end QuadraticCoefficient
end CycleQ2CubicSheetIntegration
#print axioms CycleQ2CubicSheetIntegration.transverse_reduction

namespace CycleQ2CubicSheetIntegration
open HodgeComputer.CechDeRham
section Scalar
variable {S : Type} [CommRing S]

private def polyFactor (J j₁ j₂ : S) := 36*J^2+(18*j₁-j₂)*J+3*j₁^2
private def polyFactorD (J j₁ j₂ dJ d₁ d₂ : S) :=
  72*J*dJ+(18*d₁-d₂)*J+(18*j₁-j₂)*dJ+6*j₁*d₁
private def jacThree (h a y b : S) := 1296*a^6+104976*b^6+16*h*a*y*b

/-- The coefficient of the base two-form after the pencil parameter cancels. -/
def baseNumerator (a y b : S) := 2*a^2*y^2*b^2

/-- The scalar of the final residual relative to the coordinate volume and
the root difference. The argument j denotes the inverse of the chart Jacobian. -/
def rootScalar (h a y b j : S) :=
  let J := jac h a y b
  let v := jacOne h a y b
  let w := jacTwo h a y b
  let Y := yPartial h a y b
  let N := baseNumerator a y b
  let Q := polyFactor J v w
  let dJ := -2*h*a*b*J-Y*v
  let dv := 4*h*a*b*J-Y*w
  let dw := -8*h*a*b*J-Y*jacThree h a y b
  let dN := 4*a^2*y*b^2*J+4*Y*N
  show S from -((dN*Q+N*polyFactorD J v w dJ dv dw+2*Y*N*Q)*j^5-5*N*Q*j^6*dJ)

/-- Numerator of the residual in physical coordinates after clearing the sixth
power of the chart Jacobian. -/
def rootNumerator (h a y b : S) : S :=
  let J := jac h a y b
  let v := jacOne h a y b
  let dJ := -2*h*a*b*J-yPartial h a y b*v
  J*rootScalar h a y b 1 +
    (1-J)*(5*baseNumerator a y b*polyFactor J v (jacTwo h a y b)*dJ)

theorem rootNumerator_spec (h a y b j : S) (hj : j*jac h a y b=1) :
    rootScalar h a y b j=rootNumerator h a y b*j^6 := by
  have aux (A B J : S) (hJ : j*J=1) :
      -(A*j^5-B*j^6)=(J*(-(A-B))+(1-J)*B)*j^6 := by
    linear_combination (A*j^5)*hJ
  unfold rootNumerator rootScalar
  simp only [one_pow,mul_one]
  convert aux _ _ _ hj using 1
  ring

theorem map_rootNumerator {T : Type} [CommRing T] (f : S →+* T) (h a y b : S) :
    f (rootNumerator h a y b)=rootNumerator (f h) (f a) (f y) (f b) := by
  simp only [rootNumerator,rootScalar,jac,jacOne,jacTwo,jacThree,baseNumerator,polyFactor,
    polyFactorD,yPartial,map_add,map_sub,map_mul,map_neg,map_pow,map_one,map_ofNat]

theorem rootScalar_at_one :
    rootScalar (1/2:ℚ) 1 1 1 (-1/13) = -357215216/371293 := by
  norm_num [rootScalar,jac,jacOne,jacTwo,jacThree,yPartial,baseNumerator,polyFactor,polyFactorD]

theorem base_factor_identity (h z a y b j l : S)
    (hh : 2*h=1) (hj : j*jac h a y b=1) (hl : l*(h*z*jac h a y b)=1) :
    residualFactor (numerator z a y b) j (jacOne h a y b) (jacTwo h a y b)*l =
      baseNumerator a y b*polyFactor (jac h a y b) (jacOne h a y b) (jacTwo h a y b)*j^5 := by
  let J := jac h a y b
  let v := jacOne h a y b
  let w := jacTwo h a y b
  have ez : z*l=2*j := by linear_combination 2*j*hl-2*l*h*z*hj-l*z*hh
  change residualFactor (numerator z a y b) j v w*l=baseNumerator a y b*polyFactor J v w*j^5
  change j*J=1 at hj
  unfold residualFactor numerator polyFactor baseNumerator
  linear_combination (a^2*y^2*b^2*(36*j^2+(18*v-w)*j^3+3*v^2*j^4))*ez -
    (2*a^2*y^2*b^2*j^3*(36*(j*J+1)+(18*v-w)*j))*hj

end Scalar

section ScalarDerivative
variable (F S : Type) [Field F] [CommRing S] [Algebra F S]
variable (a y b h : S)
local notation "W" => transverseDirection F S a y b h
local notation "V" => direction F S a y b
local notation "μ" => vol F S a y b

private theorem diff_transverseFlux (l : S) (hconst : ∃ c : F, h=algebraMap F S c) :
    deRhamDiff F S 2 (l • transverseFlux F S a y b h) = W l + (2*yPartial h a y b*l) • μ := by
  obtain ⟨c,hc⟩ := hconst
  have h₁ : along F S a b h=0 := hc ▸ (along F S a b).map_algebraMap c
  have h₂ : V h=0 := hc ▸ (direction F S a y b).map_algebraMap c
  obtain ⟨ha,hy,hb⟩ := direction_coords F S a y b
  have sy := along_middle F S a y b
  have dJ : along F S a b (jac h a y b)=(2*h*a*b) • μ := by
    have c2 : along F S a b (2:S)=0 := (along F S a b).map_natCast 2
    have c6 : along F S a b (6:S)=0 := (along F S a b).map_natCast 6
    have c18 : along F S a b (18:S)=0 := (along F S a b).map_natCast 18
    simp only [jac,map_sub,Derivation.leibniz,Derivation.leibniz_pow,(diagonal F S a b).1,
      (diagonal F S a b).2,sy,h₁,c2,c6,c18,smul_zero,zero_add]
    module
  have dY : V (yPartial h a y b)=(-2*h*a*b) • μ := by
    have c6 : V (6:S)=0 := (direction F S a y b).map_natCast 6
    simp only [yPartial,map_add,Derivation.leibniz,Derivation.leibniz_pow,ha,hy,hb,h₂,
      c6,smul_zero,add_zero,zero_add]
    module
  simp only [transverseFlux,transverseDirection,smul_sub,smul_smul,map_sub,diff_plane,diff_flux,
    Derivation.leibniz,map_neg,dJ,dY,sub_apply,smul_apply]
  module

theorem base_scalar_derivative (j : S) (hj : j*jac h a y b=1)
    (hconst : ∃ c : F, h=algebraMap F S c) :
    deRhamDiff F S 2
      ((baseNumerator a y b*polyFactor (jac h a y b) (jacOne h a y b) (jacTwo h a y b)*j^5) •
        transverseFlux F S a y b h) = (-rootScalar h a y b j) • μ := by
  obtain ⟨c,hc⟩ := hconst
  have hh : W h=0 := hc ▸ (transverseDirection F S a y b h).map_algebraMap c
  obtain ⟨ha,hy,hb⟩ := transverse_coords F S a y b h
  let J := jac h a y b
  let v := jacOne h a y b
  let w := jacTwo h a y b
  let Y := yPartial h a y b
  let N := baseNumerator a y b
  let Q := polyFactor J v w
  let dJ := -2*h*a*b*J-Y*v
  let dv := 4*h*a*b*J-Y*w
  let dw := -8*h*a*b*J-Y*jacThree h a y b
  let dN := 4*a^2*y*b^2*J+4*Y*N
  have c2 : W (2:S)=0 := (transverseDirection F S a y b h).map_natCast 2
  have c3 : W (3:S)=0 := (transverseDirection F S a y b h).map_natCast 3
  have c4 : W (4:S)=0 := (transverseDirection F S a y b h).map_natCast 4
  have c6 : W (6:S)=0 := (transverseDirection F S a y b h).map_natCast 6
  have c8 : W (8:S)=0 := (transverseDirection F S a y b h).map_natCast 8
  have c18 : W (18:S)=0 := (transverseDirection F S a y b h).map_natCast 18
  have c36 : W (36:S)=0 := (transverseDirection F S a y b h).map_natCast 36
  have c216 : W (216:S)=0 := (transverseDirection F S a y b h).map_natCast 216
  have c324 : W (324:S)=0 := (transverseDirection F S a y b h).map_natCast 324
  have c5832 : W (5832:S)=0 := (transverseDirection F S a y b h).map_natCast 5832
  have hdata : W J=dJ • μ ∧ W v=dv • μ ∧ W w=dw • μ ∧ W N=dN • μ := by
    refine ⟨?_,?_,?_,?_⟩ <;>
      simp only [J,v,w,Y,N,dJ,dv,dw,dN,jac,jacOne,jacTwo,jacThree,baseNumerator,
        map_sub,map_add,Derivation.leibniz,Derivation.leibniz_pow,
        c2,c4,c6,c8,c18,c36,c216,c324,c5832,hh,ha,hy,hb,smul_zero,add_zero] <;> module
  obtain ⟨hJ,hv,hw,hN⟩ := hdata
  have hQ : W Q=polyFactorD J v w dJ dv dw • μ := by
    simp only [Q,polyFactor,polyFactorD,map_add,map_sub,Derivation.leibniz,Derivation.leibniz_pow,
      c36,c18,c3,hJ,hv,hw,smul_zero,add_zero]
    module
  have hi := inverse_derivative (transverseDirection F S a y b h) μ hj hJ
  rw [diff_transverseFlux F S a y b h _ ⟨c,hc⟩]
  change W (N*Q*j^5)+(2*Y*(N*Q*j^5)) • μ = _
  simp only [Derivation.leibniz,Derivation.leibniz_pow,hN,hQ,hi]
  change _ = (-(-((dN*Q+N*polyFactorD J v w dJ dv dw+2*Y*N*Q)*j^5-5*N*Q*j^6*dJ))) • μ
  module

theorem chart_root_scalar (z j l r s : S) (hh : 2*h=1) (hj : j*jac h a y b=1)
    (hl : l*(h*z*jac h a y b)=1) (hconst : ∃ c : F, h=algebraMap F S c) :
    -((r-s) • deRhamDiff F S 2
      ((residualFactor (numerator z a y b) j (jacOne h a y b) (jacTwo h a y b)*l) •
        transverseFlux F S a y b h)) = ((r-s)*rootScalar h a y b j) • μ := by
  rw [base_factor_identity h z a y b j l hh hj hl,base_scalar_derivative F S a y b h j hj hconst]
  module

end ScalarDerivative
end CycleQ2CubicSheetIntegration
#print axioms CycleQ2CubicSheetIntegration.chart_root_scalar
