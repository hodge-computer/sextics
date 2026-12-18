import HodgeComputer.Constructions.DoubleOctic.Line

/-!
# Specialization through a pole of a rational solution

Thin specialization of `HodgeComputer.Constructions.TwistedDeRham.Specialization`
to twist `α = 1/2`.
-/

namespace DoubleOctic.Removal

open Polynomial DoubleOctic.Line DoubleOctic.Twist
noncomputable section

variable {B L : Type*} [Field B] [Field L] [Algebra B[X] L] [IsFractionRing B[X] L]
  {ι : Type*} [Fintype ι]

abbrev Solves {E : Type*} [Field E] (D : ι → Derivation ℤ E E) (H y : E) : Prop :=
  TwistedDeRham.TwistedExact (1 / 2 : ℚ) D H y

variable {H y : L} {h b : B} {D : ι → Derivation ℤ B B}

theorem specialize [CharZero B] (hH : At H h) (hh : h ≠ 0) (hy : At y b)
    (hs : Solves (fun i => space B L (D i)) H y) : Solves D h b :=
  TwistedDeRham.Specialization.specialize hH hh hy hs

end
end DoubleOctic.Removal
