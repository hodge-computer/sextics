import HodgeComputer.Constructions.CechDeRham.Core

/-!
# Chain maps on the original complexes extended from nonnegative degrees

A degreewise linear map commuting with the given natural-number
differentials extends to the actual `KComplex.ofNat` complexes. The maps
in negative degrees are zero on their original `PUnit` carriers. This
generic construction keeps geometric section carriers out of the
dependent integer case split; no carrier or differential is changed.

Prepared with OpenAI ChatGPT assistance. Development verification is
recorded separately from protected proposal acceptance.
-/

set_option autoImplicit false
noncomputable section

namespace CycleQ2KComplexOfNatChainMap

open HodgeComputer.CechDeRham

universe u v

variable {K : Type u} [CommRing K] {X Y : ℕ → Type v}
    [∀ n, AddCommGroup (X n)] [∀ n, Module K (X n)]
    [∀ n, AddCommGroup (Y n)] [∀ n, Module K (Y n)]
    (dX : ∀ n, X n →ₗ[K] X (n + 1))
    (dY : ∀ n, Y n →ₗ[K] Y (n + 1))
    (hdX : ∀ n, (dX (n + 1)).comp (dX n) = 0)
    (hdY : ∀ n, (dY (n + 1)).comp (dY n) = 0)
    (f : ∀ n, X n →ₗ[K] Y n)
    (hf : ∀ n, (dY n).comp (f n) = (f (n + 1)).comp (dX n))

/-- Extend the actual nonnegative-degree maps by the original zero maps
below zero, with the supplied differential commutation proof. -/
def ofNat : KChainMap (KComplex.ofNat X dX hdX) (KComplex.ofNat Y dY hdY) where
  f n := match n with
    | .ofNat q => f q
    | .negSucc _ => 0
  comm n := match n with
    | .ofNat q => hf q
    | .negSucc 0 => LinearMap.ext fun _ => (f 0).map_zero.symm
    | .negSucc (_ + 1) => LinearMap.ext fun _ => rfl

@[simp] theorem ofNat_f_ofNat (n : ℕ) :
    (ofNat dX dY hdX hdY f hf).f (Int.ofNat n) = f n := rfl

@[simp] theorem ofNat_f_negSucc (n : ℕ) :
    (ofNat dX dY hdX hdY f hf).f (Int.negSucc n) = 0 := rfl

end CycleQ2KComplexOfNatChainMap

#print axioms CycleQ2KComplexOfNatChainMap.ofNat
#print axioms CycleQ2KComplexOfNatChainMap.ofNat_f_ofNat
#print axioms CycleQ2KComplexOfNatChainMap.ofNat_f_negSucc
