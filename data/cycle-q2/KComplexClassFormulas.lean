import HodgeComputer.Constructions.CechDeRham.Core

/-!
# Class formulas on the original lightweight complexes

These identities keep quotient construction in an arbitrary complex, so
concrete geometric applications only supply their cochain identities.
Prepared with OpenAI ChatGPT assistance.
-/
set_option autoImplicit false
noncomputable section
namespace CycleQ2KComplexClassFormulas
open HodgeComputer.CechDeRham
universe u v
variable {K : Type u} [CommRing K]

theorem mkH_congr (C : KComplex.{u,v} K) (n : ℤ)
    (x y : C.obj n) (hx : C.d n x = 0) (hy : C.d n y = 0) (he : x = y) :
    C.mkH n x hx = C.mkH n y hy := by
  subst y
  rfl

theorem mapH_mkH_of_eq {A B : KComplex.{u,v} K} (f : KChainMap A B) (n : ℤ)
    (x : A.obj n) (hx : A.d n x = 0)
    (y : B.obj n) (hy : B.d n y = 0) (he : f.f n x = y) :
    f.mapH n (A.mkH n x hx) = B.mkH n y hy :=
  (KChainMap.mapH_mkH f n x hx).trans (mkH_congr B n _ y _ hy he)

theorem mkH_smul (C : KComplex.{u,v} K) (n : ℤ) (a : K)
    (x : C.obj n) (hx : C.d n x = 0) :
    C.mkH n (a • x) (by rw [map_smul, hx, smul_zero]) = a • C.mkH n x hx :=
  ((C.boundariesInCycles n).mkQ).map_smul a ⟨x, hx⟩

theorem mapH_mkH_scalar {C : KComplex.{u,v} K} (f : KChainMap C C) (n : ℤ)
    (x : C.obj n) (hx : C.d n x = 0) (a : K) (he : f.f n x = a • x) :
    f.mapH n (C.mkH n x hx) = a • C.mkH n x hx :=
  (mapH_mkH_of_eq f n x hx (a • x) (by rw [map_smul, hx, smul_zero]) he).trans
    (mkH_smul C n a x hx)

end CycleQ2KComplexClassFormulas
end
#print axioms CycleQ2KComplexClassFormulas.mapH_mkH_of_eq
#print axioms CycleQ2KComplexClassFormulas.mapH_mkH_scalar
