# Cartier detection in two parameters

These modules turn a calculation in characteristic seven into an obstruction
to expressing a rational function as a sum of two derivatives in characteristic
zero. They come from the proof of [`short-power-five`](../../../../../data/short-power-five/solution.md)
and are also used in [`quadric-contact-residual`](../../../../../data/quadric-contact-residual/solution.md).
Both applications supply a coordinate chart, a marked coefficient and a
Cartier identity for its Taylor series.

Import `HodgeComputer.Constructions.Cartier.PowerCoordinates` for the complete
interface. The declarations retain the namespaces `Power.Place` and `Power.Hasse`.

- [`PowerGauss.lean`](PowerGauss.lean) compares fractions regular at a marked
  point with fractions whose denominator remains a nonzero polynomial modulo
  seven. A fixed power of seven clears the latter obstruction for any given pair
  of rational functions.
- [`PowerHasse.lean`](PowerHasse.lean) develops divided derivatives and their
  product and commutation rules.
- [`PowerStable.lean`](PowerStable.lean) proves stability under divided
  derivatives from a first-order change of coordinates.
- [`PowerTaylor.lean`](PowerTaylor.lean) constructs the reduced Taylor expansion.
  `Power.Hasse.obstruct` uses nonvanishing along the diagonal of orders
  \((7^j-1,7^j-1)\) to exclude a sum of derivatives.
- [`PowerCoordinates.lean`](PowerCoordinates.lean) constructs commuting
  derivations from the inverse Jacobian and proves stability in both rings.
