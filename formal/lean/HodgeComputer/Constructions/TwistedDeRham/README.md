# Kummer-twisted de Rham connections and unconditional singular specialization

Target-independent algebraic machinery formalizing the rank-one Kummer connection \(\nabla_{H,\alpha,d}(x)=d(x)-\alpha\cdot d(H)\cdot x/H\) for an arbitrary rational twist parameter \(\alpha\in\mathbb Q\), rising-factorial twisted pole symbols, the algebraic coniveau exactness predicate \(\mathcal N^1(H,\alpha)\) (`TwistedExact`), and unconditional pole-removal specialization along a rational line (`Specialization.specialize`), as developed in [Chapter 1](../../../../../docs/01-certificates.md#kummer-twisted-de-rham-realization-and-unconditional-specialization).

Import individual modules under `HodgeComputer.Constructions.TwistedDeRham`.

## Modules

- **`Connection.lean`** (`TwistedDeRham`): defines `op α H d`, proves flatness (`commute`), rising-factorial pole symbols (`rise`, `symb`, `op_symb`), and `TwistedExact α D H y` together with linearity and \(\mathcal D\)-module stability (`TwistedExact.apply`) under commuting derivations.
- **`Specialization.lean`** (`TwistedDeRham.Specialization`): defines regularity at zero `At` in `FractionRing B[X]`, commuting spatial and parameter derivations (`space`, `time`), denominator regularization (`regularize`), and the unconditional singular specialization theorem (`specialize`), specializing any twisted-divergence primitive at `s = 0` whenever `H(0) = h ≠ 0` with no smoothness hypothesis.

Build with:

```bash
lake build HodgeComputer.Constructions.TwistedDeRham.Specialization
```
