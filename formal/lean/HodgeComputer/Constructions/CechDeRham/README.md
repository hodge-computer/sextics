# Algebraic Čech–de Rham cohomology, purity, and Künneth

Target-independent algebraic de Rham cohomology for separated schemes over a commutative ring or characteristic-zero field, extracted from the [`four-plus-two-residual`](../../../../../data/four-plus-two-residual/solution.md) solution.

Import the individual modules; declarations lie in the namespace `HodgeComputer.CechDeRham`.

| Module | Mathematical role |
| --- | --- |
| `Core` | `ℤ`-indexed cochain complexes `KComplex K`, chain homotopies, quasi-isomorphisms, and the algebraic de Rham complex `deRhamComplex K A` via the parity-twisted super-dual derivation on `ExteriorAlgebra A (KaehlerDifferential K A)`. |
| `Bicomplex` | First-quadrant bicomplexes `KBicomplex K`, total complexes, staircase acyclic-row/column quasi-isomorphism theorems, mapping fibers `KComplex.fib`, long exact sequences, and octahedral triple lemmas. |
| `Local` | Étale and localization base change of exterior powers of Kähler differentials, diamond-free `K`-algebra of scheme sections `Sec sX U`, and exactness of the augmented affine Čech complex. |
| `Complex` | Finite affine covers `FinAffineCover X` on separated schemes, the Čech–de Rham bicomplex and total complex `cechDeRhamComplex sX U`, refinement and pullback chain maps, and canonical cover-independent cohomology `H_dR`. |
| `Operations` | Alexander–Whitney cup product `cechCup` and `H_dR_cup` with graded Leibniz rule and functoriality, plus the characteristic-zero alternating Čech subcomplex quasi-isomorphism. |
| `Support` | Supported algebraic de Rham cohomology `H_dR_support` via mapping fibers, Zariski excision, Mayer–Vietoris sequences, and local-to-global support vanishing. |
| `PermRegular` | Permutable regular sequences `IsPermRegular A t`, concrete algebraic local cohomology `localCohomMod A t`, and Cartan/exterior local de Rham acyclicity without completions or Noetherianity hypotheses. |
| `PermRegularTools` | Permanence of permutable regular sequences under ring isomorphisms, free algebra extensions, arbitrary localizations, and triangular/monic criteria. |
| `PurityCech` | Augmented alternating Čech complex `algAugCech A t` and pure algebraic local Čech–de Rham bicomplex purity below twice the codimension. |
| `PurityLocal` | Scheme-level local algebraic de Rham purity (`H^n_{X \ W}(X) = 0` for `n < 2c`) from permutable regular sequences on affine charts and open covers. |
| `PurityKunneth` | Supported cohomology vanishing on product complements `(X \ U) × (Y \ V)` and general vanishing below degree `2`. |
| `KunnethAlgebra` | Tensor product of `KComplex K`, splitting of non-negative complexes over a field `K` into their cohomology, the linear-algebraic Künneth isomorphism `kunnethAlgEquiv`, and affine Künneth for `deRhamComplex`. |
| `KunnethProduct` | Abstract product-scheme data `KProdData sX sY sP` isolating the fiber-product hypotheses needed for Čech-level Künneth. |
| `KunnethPullback` | Separation of fiber products (`pullback_isSeparated`), canonical product data `KProdData.ofPullback` on `X ×_K Y`, and open restrictions `KProdData.restrictLeft` / `restrictRight`. |
| `KunnethMayerVietoris` | Two-out-of-three for quasi-isomorphisms and the homological Mayer–Vietoris comparison theorem `KChainMap.isQuasiIso_of_mv`. |
| `KunnethCup` | The Čech–de Rham cup product as a chain map `cechCupChainMap` on `tensorComplex`, compatible with pullbacks and affine augmentations. |
| `KunnethScheme` | The chain-level external cross product `kunnethChainMap` for `KProdData` and its affine base case. |
| `KunnethInduction` | Two-variable Mayer–Vietoris induction on finite affine cover sizes proving `kunnethChainMap_isQuasiIso` for arbitrary separated `K`-schemes over a field `K`. |
| `Kunneth` | Canonical cover-independent scheme Künneth isomorphism `H_dR_kunnethEquiv` and its naturality under pullbacks. |
| `KunnethPushforward` | Associativity of `H_dR_cup`, Künneth compatibility with cup products and single-summand projections, eigenspace decomposition, and dual-functional extraction (`exists_ker_ne_zero_of_tensor_vanish`). |

Build all modules with:

```bash
lake build \
  HodgeComputer.Constructions.CechDeRham.Core \
  HodgeComputer.Constructions.CechDeRham.Bicomplex \
  HodgeComputer.Constructions.CechDeRham.Local \
  HodgeComputer.Constructions.CechDeRham.Complex \
  HodgeComputer.Constructions.CechDeRham.Operations \
  HodgeComputer.Constructions.CechDeRham.Support \
  HodgeComputer.Constructions.CechDeRham.PermRegular \
  HodgeComputer.Constructions.CechDeRham.PermRegularTools \
  HodgeComputer.Constructions.CechDeRham.PurityCech \
  HodgeComputer.Constructions.CechDeRham.PurityLocal \
  HodgeComputer.Constructions.CechDeRham.PurityKunneth \
  HodgeComputer.Constructions.CechDeRham.KunnethAlgebra \
  HodgeComputer.Constructions.CechDeRham.KunnethProduct \
  HodgeComputer.Constructions.CechDeRham.KunnethPullback \
  HodgeComputer.Constructions.CechDeRham.KunnethMayerVietoris \
  HodgeComputer.Constructions.CechDeRham.KunnethCup \
  HodgeComputer.Constructions.CechDeRham.KunnethScheme \
  HodgeComputer.Constructions.CechDeRham.KunnethInduction \
  HodgeComputer.Constructions.CechDeRham.Kunneth \
  HodgeComputer.Constructions.CechDeRham.KunnethPushforward
```
