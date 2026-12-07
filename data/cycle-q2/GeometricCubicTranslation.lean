import Proposal.GeometricCubicSheetIntegration
import Mathlib.Algebra.MvPolynomial.Derivation

/-! Polynomial translation of the three cubic roots. Its flux is closed, and
multiplication by a root difference commutes with differentiation along it. -/
noncomputable section
namespace CycleQ2CubicTranslation
open HodgeComputer.CechDeRham CycleQ2CubicSheetIntegration MvPolynomial

section Chart
variable {S : Type} [CommRing S]

def velocity (k m h a y b : S) : Fin 3 → S :=
  let q := k*y
  let c := k*a^3*b
  let Y := yPartial h a y b
  ![3*m*a^3*Y+2*q*(6*b^5+h*a*y)-c*k*a^3,
    -3*m*a^2*jac h a y b,
    -9*m*a^2*Y*b-2*q*(6*a^5+h*y*b)+3*c*k*a^2*b]

end Chart
section Forms
variable (F S : Type) [Field F] [CommRing S] [Algebra F S] (x : Fin 3 → S)

/-- Contraction of the three coordinate differentials with the given vector. -/
def contraction (v : Fin 3 → S) :=
  v 0 • plane F S (x 1) (x 2) - v 1 • plane F S (x 0) (x 2) + v 2 • plane F S (x 0) (x 1)

def flow (v : Fin 3 → S) : Derivation F S (deRhamModule F S 3) :=
  v 0 • along F S (x 1) (x 2) - v 1 • along F S (x 0) (x 2) + v 2 • along F S (x 0) (x 1)

local notation "μ" => vol F S (x 0) (x 1) (x 2)

private theorem flow_coords (v : Fin 3 → S) (i : Fin 3) : flow F S x v (x i)=v i • μ := by
  have h₀ : along F S (x 1) (x 2) (x 0)=μ := rfl
  have h₁ := along_middle F S (x 0) (x 1) (x 2)
  have h₂ : along F S (x 0) (x 1) (x 2)=μ := cycle_vol F S _ _ _
  fin_cases i <;> simp [flow,h₀,h₁,h₂,(diagonal F S _ _).1,(diagonal F S _ _).2]

theorem diff_contraction (v : Fin 3 → S) (f : S) :
    deRhamDiff F S 2 (f • contraction F S x v) = flow F S x v f +
      f • (along F S (x 1) (x 2) (v 0)-along F S (x 0) (x 2) (v 1)+along F S (x 0) (x 1) (v 2)) := by
  simp only [contraction,flow,smul_add,smul_sub,smul_smul,map_add,map_sub,diff_plane,
    Derivation.leibniz,add_apply,sub_apply,smul_apply]
  module

abbrev Poly (F : Type) [Field F] := MvPolynomial (Fin 3) F

theorem flow_eval (v : Fin 3 → Poly F) (p : Poly F) :
    flow F S x (fun i => aeval x (v i)) (aeval x p) =
      aeval x (mkDerivation F v p) • μ := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq,add_smul]
  | mul_X p i hp =>
    simp only [map_mul,aeval_X,Derivation.leibniz,hp,flow_coords,mkDerivation_X,
      smul_eq_mul,map_add,map_mul,aeval_X]
    module

def vPoly (k m h : F) : Fin 3 → Poly F :=
  velocity (C k) (C m) (C h) (X 0) (X 1) (X 2)

def translate (k m h : F) := mkDerivation F (vPoly F k m h)

private theorem diff2 (v : Fin 3 → Poly F) :
    mkDerivation F v (2:Poly F) = 0 := (mkDerivation F v).map_natCast 2

private theorem diff3 (v : Fin 3 → Poly F) :
    mkDerivation F v (3:Poly F) = 0 := (mkDerivation F v).map_natCast 3

private theorem diff6 (v : Fin 3 → Poly F) :
    mkDerivation F v (6:Poly F) = 0 := (mkDerivation F v).map_natCast 6

private theorem diff9 (v : Fin 3 → Poly F) :
    mkDerivation F v (9:Poly F) = 0 := (mkDerivation F v).map_natCast 9

private theorem diff18 (v : Fin 3 → Poly F) :
    mkDerivation F v (18:Poly F) = 0 := (mkDerivation F v).map_natCast 18

private theorem closed_poly (k m h : F) :
    mkDerivation F (![1,0,0] : Fin 3 → Poly F) (vPoly F k m h 0) +
    mkDerivation F (![0,1,0] : Fin 3 → Poly F) (vPoly F k m h 1) +
    mkDerivation F (![0,0,1] : Fin 3 → Poly F) (vPoly F k m h 2) = 0 := by
  simp [vPoly,velocity,jac,yPartial,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,
    mkDerivation_X, diff2, diff3, diff6, diff9, diff18]
  ring

theorem diff_translation (k m h : F) (b : S) :
    let v := fun i => aeval x (vPoly F k m h i)
    deRhamDiff F S 2 (b • contraction F S x v) = flow F S x v b := by
  dsimp only
  rw [diff_contraction]
  have h₀ := flow_eval F S x (![1,0,0] : Fin 3 → Poly F) (vPoly F k m h 0)
  have h₁ := flow_eval F S x (![0,1,0] : Fin 3 → Poly F) (vPoly F k m h 1)
  have h₂ := flow_eval F S x (![0,0,1] : Fin 3 → Poly F) (vPoly F k m h 2)
  simp [flow] at h₀ h₁ h₂
  have hz := congrArg (fun p : Poly F => aeval x p • μ) (closed_poly F k m h)
  simp only [map_add,add_smul,map_zero,zero_smul] at hz
  rw [←h₀,←h₁,←h₂] at hz
  simp only [sub_eq_add_neg,hz,smul_zero,add_zero]

def chartJac (h : F) : Poly F := jac (C h) (X 0) (X 1) (X 2)
def speed (k m h : F) : Poly F := translate F k m h (chartJac F h)

theorem speed_formula (k m h : F) :
    speed F k m h =
      (36*X 0^5-2*C h*X 1*X 2)*vPoly F k m h 0 -
      (2*C h*X 0*X 2)*vPoly F k m h 1 +
      (-108*X 2^5-2*C h*X 0*X 1)*vPoly F k m h 2 := by
  simp [speed,translate,chartJac,jac,Derivation.leibniz,Derivation.leibniz_pow,smul_eq_mul,diff2,diff6,diff18]
  ring

theorem translation_coefficients (k m h : F) :
    let a : Poly F := X 0
    let y : Poly F := X 1
    let b : Poly F := X 2
    let K := C k
    let H := K*a^2*chartJac F h
    let T := translate F k m h
    T (K*y) = -3*C m*H ∧ T (K*a^3*b) = -2*(K*y)*H ∧
      T (constantTerm (C h) a y b) = -(K*a^3*b)*H := by
  dsimp only
  refine ⟨?_,?_,?_⟩ <;>
    simp [translate,chartJac,vPoly,velocity,jac,yPartial,constantTerm,Derivation.leibniz,
      Derivation.leibniz_pow,smul_eq_mul] <;> ring

section Root
variable {K A U : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup U]
  [Module A U] [Module K U]

theorem root_translation (D : Derivation K A U) (w : U) (m q c d r e H : A)
    (hm : D m=0) (hq : D q=(-3*m*H) • w) (hc : D c=(-2*q*H) • w)
    (hd : D d=(-c*H) • w) (hf : m*r^3+q*r^2+c*r+d=0)
    (he : e*(3*m*r^2+2*q*r+c)=1) : D r=H • w := by
  have h := congrArg D hf
  simp only [map_add,map_zero,Derivation.leibniz,Derivation.leibniz_pow,hm,hq,hc,hd,smul_zero,add_zero] at h
  have hh : (3*m*r^2+2*q*r+c) • (D r-H • w) = 0 := by
    convert h using 1
    module
  have eq := congrArg (fun v : U => e • v) hh
  simpa only [smul_smul,he,one_smul,smul_zero,sub_eq_zero] using eq

end Root

/-- One integration by parts, including the derivative of the transverse speed. -/
private theorem peel {K A U : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup U] [Module A U] [Module K U] (D : Derivation K A U) (w : U)
    (b Tb j s S TS g : A) (l n : ℕ) (hb : D b=Tb • w)
    (hj : D j=(-j^2*S) • w) (hs : D s=(-s^2*TS) • w)
    (hg : D g=0) (hinv : s*S=1) (hn : g*((n+1:ℕ):A)=1) :
    D (-g*b*s^(l+1)*j^(n+1)) =
      (b*s^l*j^(n+2) - (g*(S*Tb-((l+1:ℕ):A)*TS*b))*s^(l+2)*j^(n+1)) • w := by
  let u := (l+1:ℕ)
  let t := (n+1:ℕ)
  let L := (-g*Tb*s^(l+1) + g*b*(u:A)*s^l*s^2*TS)*j^(n+1) +
    g*b*s^(l+1)*(t:A)*j^n*j^2*S
  calc
    _ = L • w := by
      simp only [Derivation.leibniz,Derivation.leibniz_pow,map_neg,hg,hb,hj,hs,neg_zero,
        smul_zero,add_zero,Nat.add_sub_cancel,L,u,t]
      module
    _ = _ := by
      apply congrArg (fun v : A => v • w)
      dsimp only [L,u,t]
      simp only [pow_succ]
      linear_combination (b*s^l*j^n*j^2)*(hinv+(s*S)*hn) + (g*Tb*s^l*s*j^n*j)*hinv

/-- Polynomial numerators after removing successive powers of the chart Jacobian.
The division by a natural number occurs in the coefficient field. -/
def next (k m h : F) (i n : ℕ) (A : Poly F) : Poly F :=
  C ((n:F)⁻¹) * (speed F k m h * translate F k m h A -
    (i:Poly F) * translate F k m h (speed F k m h) * A)

def correction (A : Poly F) (j s : S) (e n : ℕ) : S :=
  -algebraMap F S ((n:F)⁻¹) * aeval x A * s^e*j^n

variable [CharZero F]

private theorem peel_chart (k m h : F) (j s : S) (A : Poly F) (i n : ℕ)
    (hj : j*aeval x (chartJac F h)=1) (hs : s*aeval x (speed F k m h)=1) :
    let v := fun i => aeval x (vPoly F k m h i)
    flow F S x v (correction F S x A j s (i+1) (n+1)) =
      (aeval x A*s^i*j^(n+2) - aeval x (next F k m h (i+1) (n+1) A)*s^(i+2)*j^(n+1)) • μ := by
  dsimp only
  let v := fun i => aeval x (vPoly F k m h i)
  let D := flow F S x v
  have evalT (B : Poly F) : D (aeval x B) = aeval x (translate F k m h B) • μ :=
    flow_eval F S x (vPoly F k m h) B
  have hn : algebraMap F S (((n+1:ℕ):F)⁻¹)*((n+1:ℕ):S)=1 := by
    simpa only [map_mul,map_natCast,map_one] using
      congrArg (algebraMap F S) (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n) : ((n+1:ℕ):F)≠0))
  have he := peel D μ (aeval x A) (aeval x (translate F k m h A)) j s
    (aeval x (speed F k m h)) (aeval x (translate F k m h (speed F k m h)))
    (algebraMap F S (((n+1:ℕ):F)⁻¹)) i n (evalT A)
    (inverse_derivative D μ hj (evalT _)) (inverse_derivative D μ hs (evalT _))
    (D.map_algebraMap _) hs hn
  simpa only [correction,next,map_mul,map_sub,map_natCast,aeval_C] using he

def peeled (k m h : F) (A : Poly F) : ℕ → Poly F
  | 0 => A
  | i+1 => next F k m h (2*i+1) (5-i) (peeled k m h A i)

def translationForm (k m h : F) (A : Poly F) (j s ρ : S) :=
  let v := fun i => aeval x (vPoly F k m h i)
  let f i := correction F S x (peeled F k m h A i) j s (2*i+1) (5-i)
  (ρ*(f 0+f 1+f 2+f 3+f 4)) • contraction F S x v

theorem translationForm_diff (k m h : F) (A : Poly F) (j s ρ : S)
    (hj : j*aeval x (chartJac F h)=1) (hs : s*aeval x (speed F k m h)=1)
    (hρ : flow F S x (fun i => aeval x (vPoly F k m h i)) ρ=0) :
    deRhamDiff F S 2 (translationForm F S x k m h A j s ρ) =
      (ρ*(aeval x A*j^6 - aeval x (peeled F k m h A 5)*s^10*j)) • μ := by
  unfold translationForm
  rw [diff_translation,Derivation.leibniz,hρ,smul_zero,add_zero]
  simp only [map_add]
  have h₀ := peel_chart F S x k m h j s (peeled F k m h A 0) 0 4 hj hs
  have h₁ := peel_chart F S x k m h j s (peeled F k m h A 1) 2 3 hj hs
  have h₂ := peel_chart F S x k m h j s (peeled F k m h A 2) 4 2 hj hs
  have h₃ := peel_chart F S x k m h j s (peeled F k m h A 3) 6 1 hj hs
  have h₄ := peel_chart F S x k m h j s (peeled F k m h A 4) 8 0 hj hs
  rw [h₀,h₁,h₂,h₃,h₄]
  simp only [peeled,pow_zero,mul_one]
  module

/-- Three-form remaining after translation. -/
def lastTerm (k m h : F) (A : Poly F) (j s ρ : S) :=
  (ρ*(aeval x (peeled F k m h A 5)*s^10*j)) • μ

/-- Initial three-form for the same chart numerator. -/
def firstTerm (A : Poly F) (j ρ : S) := (ρ*(aeval x A*j^6)) • μ

theorem translation_parts (k m h : F) (A : Poly F) (j s ρ : S)
    (hj : j*aeval x (chartJac F h)=1) (hs : s*aeval x (speed F k m h)=1)
    (hρ : flow F S x (fun i => aeval x (vPoly F k m h i)) ρ=0) :
    deRhamDiff F S 2 (translationForm F S x k m h A j s ρ) =
      firstTerm F S x A j ρ - lastTerm F S x k m h A j s ρ := by
  rw [translationForm_diff F S x k m h A j s ρ hj hs hρ]
  unfold firstTerm lastTerm
  module

omit [CharZero F] in
/-- At any two simple roots in the same chart the translation acts by the same
scalar, so the difference can be taken outside integration by parts. -/
theorem invariant_difference (k m h : F) (r s er es : S)
    (hr : algebraMap F S m*r^3+(algebraMap F S k*x 1)*r^2+
      (algebraMap F S k*x 0^3*x 2)*r+constantTerm (algebraMap F S h) (x 0) (x 1) (x 2)=0)
    (hs : algebraMap F S m*s^3+(algebraMap F S k*x 1)*s^2+
      (algebraMap F S k*x 0^3*x 2)*s+constantTerm (algebraMap F S h) (x 0) (x 1) (x 2)=0)
    (her : er*slope (algebraMap F S m) (algebraMap F S k*x 1) (algebraMap F S k*x 0^3*x 2) r=1)
    (hes : es*slope (algebraMap F S m) (algebraMap F S k*x 1) (algebraMap F S k*x 0^3*x 2) s=1) :
    flow F S x (fun i => aeval x (vPoly F k m h i)) (r-s)=0 := by
  let T := flow F S x (fun i => aeval x (vPoly F k m h i))
  obtain ⟨hq,hc,hd⟩ := translation_coefficients F k m h
  have ev (B : Poly F) : T (aeval x B) = aeval x (translate F k m h B) • μ :=
    flow_eval F S x _ B
  have eq := ev (C k * X 1)
  have ec := ev (C k * X 0^3*X 2)
  have ed := ev (constantTerm (C h) (X 0) (X 1) (X 2))
  rw [hq] at eq
  rw [hc] at ec
  rw [hd] at ed
  simp only [constantTerm,map_add,map_mul,map_pow,map_one,aeval_C,aeval_X,map_neg,map_ofNat] at eq ec ed
  simp only [← map_add] at ed
  rw [map_sub,root_translation T μ _ _ _ _ r er _ (T.map_algebraMap _) eq ec ed hr her,
    root_translation T μ _ _ _ _ s es _ (T.map_algebraMap _) eq ec ed hs hes,sub_self]

end Forms
end CycleQ2CubicTranslation

#print axioms CycleQ2CubicTranslation.translationForm_diff
