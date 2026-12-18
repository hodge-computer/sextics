# Twisted de Rham connections and singular specialization

Target-independent algebraic machinery formalizing the rank-one twisted connection \(\nabla_{H,\alpha,d}(x)=d(x)-\alpha\cdot d(H)\cdot x/H\) for an arbitrary rational twist parameter \(\alpha\in\mathbb Q\), rising-factorial twisted pole symbols, the twisted-divergence exactness predicate \(\mathcal N^1(H,\alpha)\) (`TwistedExact`), and pole-removal specialization along a rational line (`Specialization.specialize`), as developed in [Chapter 1](../../../../../docs/01-certificates.md#twisted-divergence-and-singular-specialization).

Import individual modules under `HodgeComputer.Constructions.TwistedDeRham`.

## Modules

- **`Connection.lean`** (`TwistedDeRham`): defines `op α H d`, proves flatness (`commute`), rising-factorial pole symbols (`rise`, `symb`, `op_symb`), and `TwistedExact α D H y` together with linearity and \(\nabla\)-stability (`TwistedExact.apply`) under commuting derivations.
- **`Specialization.lean`** (`TwistedDeRham.Specialization`): defines regularity at zero `At` in `FractionRing B[X]`, commuting spatial and parameter derivations (`space`, `time`), denominator regularization (`regularize`), and the singular specialization theorem (`specialize`), specializing any twisted-divergence primitive at `s = 0` whenever `H(0) = h ≠ 0` with no smoothness hypothesis.

Build with:

```bash
lake build HodgeComputer.Constructions.TwistedDeRham.Specialization
```
