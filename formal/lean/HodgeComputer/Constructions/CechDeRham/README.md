# Algebraic Čech–de Rham cohomology, purity, and Künneth

Target-independent algebraic de Rham cohomology for separated schemes over a commutative ring or characteristic-zero field, used by [`cycle-q2`](../../../../../data/cycle-q2/solution.md) and [`quadric-contact-residual`](../../../../../data/quadric-contact-residual/solution.md).

Import the individual modules; declarations lie in the namespace `HodgeComputer.CechDeRham`.

| Module | Mathematical role |
| --- | --- |
| [`Core.lean`](Core.lean) | `ℤ`-indexed cochain complexes `KComplex K`, chain homotopies, quasi-isomorphisms, and the algebraic de Rham complex `deRhamComplex K A` via the parity-twisted super-dual derivation on `ExteriorAlgebra A (KaehlerDifferential K A)`. |
| [`Bicomplex.lean`](Bicomplex.lean) | First-quadrant bicomplexes `KBicomplex K`, total complexes, staircase acyclic-row/column quasi-isomorphism theorems, mapping fibers `KComplex.fib`, long exact sequences, and octahedral triple lemmas. |
| [`Local.lean`](Local.lean) | Étale and localization base change of exterior powers of Kähler differentials, diamond-free `K`-algebra of scheme sections `Sec sX U`, and exactness of the augmented affine Čech complex. |
| [`Complex.lean`](Complex.lean) | Finite affine covers `FinAffineCover X` on separated schemes, the Čech–de Rham bicomplex and total complex `cechDeRhamComplex sX U`, refinement and pullback chain maps, and canonical cover-independent cohomology `H_dR`. |
| [`Operations.lean`](Operations.lean) | Alexander–Whitney cup product `cechCup` and `H_dR_cup` with graded Leibniz rule and functoriality, plus the characteristic-zero alternating Čech subcomplex quasi-isomorphism. |
| [`Support.lean`](Support.lean) | Supported algebraic de Rham cohomology `H_dR_support` via mapping fibers, Zariski excision, Mayer–Vietoris sequences, and local-to-global support vanishing. |
| [`SupportPair.lean`](SupportPair.lean) | Compatible pairs of covers and functorial, cover-independent pullbacks of supported classes |
| [`SupportPairGlobal.lean`](SupportPairGlobal.lean) | Computing the restriction from a global pair on any chosen subordinate covers |
| [`PermRegular.lean`](PermRegular.lean) | Permutable regular sequences `IsPermRegular A t`, concrete algebraic local cohomology `localCohomMod A t`, and Cartan/exterior local de Rham acyclicity without completions or Noetherianity hypotheses. |
| [`PermRegularTools.lean`](PermRegularTools.lean) | Permanence of permutable regular sequences under ring isomorphisms, free algebra extensions, arbitrary localizations, and triangular/monic criteria. |
| [`PurityCech.lean`](PurityCech.lean) | Augmented alternating Čech complex `algAugCech A t` and pure algebraic local Čech–de Rham bicomplex purity below twice the codimension. |
| [`PurityLocal.lean`](PurityLocal.lean) | Scheme-level local algebraic de Rham purity (`H^n_{X \ W}(X) = 0` for `n < 2c`) from permutable regular sequences on affine charts and open covers. |
| [`PurityKunneth.lean`](PurityKunneth.lean) | Supported cohomology vanishing on product complements `(X \ U) × (Y \ V)` and general vanishing below degree `2`. |
| [`KunnethAlgebra.lean`](KunnethAlgebra.lean) | Tensor product of `KComplex K`, splitting of non-negative complexes over a field `K` into their cohomology, the linear-algebraic Künneth isomorphism `kunnethAlgEquiv`, and affine Künneth for `deRhamComplex`. |
| [`KunnethProduct.lean`](KunnethProduct.lean) | Abstract product-scheme data `KProdData sX sY sP` isolating the fiber-product hypotheses needed for Čech-level Künneth. |
| [`KunnethPullback.lean`](KunnethPullback.lean) | Separation of fiber products (`pullback_isSeparated`), canonical product data `KProdData.ofPullback` on `X ×_K Y`, and open restrictions `KProdData.restrictLeft` / `restrictRight`. |
| [`KunnethMayerVietoris.lean`](KunnethMayerVietoris.lean) | Two-out-of-three for quasi-isomorphisms and the homological Mayer–Vietoris comparison theorem `KChainMap.isQuasiIso_of_mv`. |
| [`KunnethCup.lean`](KunnethCup.lean) | The Čech–de Rham cup product as a chain map `cechCupChainMap` on `tensorComplex`, compatible with pullbacks and affine augmentations. |
| [`KunnethScheme.lean`](KunnethScheme.lean) | The chain-level external cross product `kunnethChainMap` for `KProdData` and its affine base case. |
| [`KunnethInduction.lean`](KunnethInduction.lean) | Two-variable Mayer–Vietoris induction on finite affine cover sizes proving `kunnethChainMap_isQuasiIso` for arbitrary separated `K`-schemes over a field `K`. |
| [`Kunneth.lean`](Kunneth.lean) | Canonical cover-independent scheme Künneth isomorphism `H_dR_kunnethEquiv` and its naturality under pullbacks. |
| [`KunnethPushforward.lean`](KunnethPushforward.lean) | Associativity of `H_dR_cup`, Künneth compatibility with cup products and single-summand projections, eigenspace decomposition, and dual-functional extraction (`exists_ker_ne_zero_of_tensor_vanish`). |
| [`CechHodge.lean`](CechHodge.lean) | Fixed-form-degree Čech cohomology `H_cech`, cocycles closed for both differentials, refinement maps, and two-step lifts to total de Rham cohomology. |
| [`CartierPolynomial.lean`](CartierPolynomial.lean) | Relative Frobenius twists, intrinsic inverse Cartier, and an explicit all-degree polynomial Cartier homotopy and cohomology equivalence; no perfectness assumption on the coefficient ring. |
| [`CartierEtale.lean`](CartierEtale.lean) | Frobenius squares for localizations and standard étale presentations, transport of the polynomial contraction, natural étale Cartier operators, and coordinate residue formulas. |
| [`CechCartier.lean`](CechCartier.lean) | Étale Čech Cartier lifts on closed forms, refinement compatibility, and the primitive-independent induced action on Čech \(H^1\). |
| [`FiniteTraceResidue.lean`](FiniteTraceResidue.lean) | Finite separable differential trace in arbitrary characteristic, compatibility with exterior differentiation and towers, Laurent residues, and polynomial-chart zero/infinity residue identities. |
| [`CurveTrace.lean`](CurveTrace.lean) | `TwoOpenResidue.ofFiniteDiffTrace`, two-open splitting, and a descended `curveTrace` on coherent Čech cohomology, with chart regularity and differential compatibility stated explicitly. |
| [`CurveTraceRefinement.lean`](CurveTraceRefinement.lean) | Invariance of the two-open residue of a Čech class under refinement |
| [`IntegralTrace.lean`](IntegralTrace.lean) | Regularity of differential trace over characteristic-zero discrete valuation rings and height-one localizations |
| [`LaurentTrace.lean`](LaurentTrace.lean) | Trace of two-forms integral over the Laurent chart, residues and base change |
| [`LaurentCurveTrace.lean`](LaurentCurveTrace.lean) | The Laurent residue as a linear two-open trace on coherent cohomology |
| [`LaurentRational.lean`](LaurentRational.lean) | The Laurent and polynomial charts in a rational function field and residue under base change |
| [`LaurentComponent.lean`](LaurentComponent.lean) | Field-valued points of the generic fiber of an integral Laurent extension |
| [`LaurentRationalCurve.lean`](LaurentRationalCurve.lean) | Two-open integration on a finite cover of a projective line |
| [`LaurentResidueBasis.lean`](LaurentResidueBasis.lean) | Independence of the choice of basis for time differentials |
| [`LaurentTensor.lean`](LaurentTensor.lean) | Compatibility of Laurent coordinates with extension of the base ring |
| [`CartierTrace.lean`](CartierTrace.lean) | Cartier–Trace compatibility \((\mathrm{CT})\), relative Frobenius base change, Laurent residue compatibility, and semilinear non-exactness criteria for invertible Cartier matrices. |
| [`ProjectiveResidue.lean`](ProjectiveResidue.lean) | `ProjectiveRegularPair`, projective two-open fraction classes, Artinian trace, and denominator step-down criteria transporting nonvanishing. |
| [`RegularImmersionClass.lean`](RegularImmersionClass.lean) | Local codimension-\(c\) logarithmic fundamental classes in supported degree \(2c\), invariance under \(\mathrm{GL}_c\) changes of generators, excision, and global fundamental classes glued from transition matrices and purity. |
| [`RegularImmersionCharts.lean`](RegularImmersionCharts.lean) | Differential charts: permutation regularity and purity from a basis of Kähler differentials, generator independence from equality of ideals, finite atlases, and the supported fundamental class glued from an atlas (`atlasFundamentalClass`). |
| [`CornerFunctional.lean`](CornerFunctional.lean) | Linear functionals on one corner of the Čech–de Rham complex that kill exact forms and forms restricted from faces, the maps they induce on `H_dR`, and their transport along morphisms (`CornerFunctional.comap`). |
| [`CornerSlant.lean`](CornerSlant.lean) | Slant products of forms on a tensor product along a functional on one factor, the slant corner functional `KProdData.cornerSlant` on a product cover, the chart class `chartClass`, the cochain description `chartClass_kunnethPushforward` of `kunnethPushforward` along a corner functional, and injectivity of the chart class on affine schemes (`chartClass_injective`). |
| [`ResidueTraceBinding.lean`](ResidueTraceBinding.lean) | Supported cup products, iterated logarithmic residues, Künneth pushforward trace–residue binding \((\mathrm{BT})\), and supported eigenvector extraction retaining a nonzero trace pairing. |

## Computing supported restrictions and regular residues

To test a global supported class on a specific atlas use `AffineOpenCoverSystem.Inclusion.global_restrict_eq_map`. It compares the canonical restriction to a map of pairs on the chosen covers. It requires a commuting square and compatible choices of indices on the ambient space and its open subscheme.

For a finite projection to a projective line, use the two inverse images of the affine charts. The Laurent residue of an overlap two-form gives a one-form on the base. Its integrality across a discrete valuation ring follows from differential trace at height-one primes. The integral and Laurent trace arguments in [`IntegralTrace.lean`](IntegralTrace.lean) and [`LaurentTrace.lean`](LaurentTrace.lean) adapt `benediamond`’s DVR differential-trace construction. The application must supply the finite projection and compare its residue with any independently defined trace.

## Cartier–Trace, Gysin classes, and trace–residue binding

These ten additional shared modules accompany the [`quadric-contact-residual` construction](../../../../../data/quadric-contact-residual/solution.md) and have been independently replayed with `leanchecker`. Their declarations remain in `HodgeComputer.CechDeRham`; import the individual modules needed by an application.

The Cartier construction starts over a ring of prime characteristic with the relative Frobenius twist. `CartierPolynomial` proves the polynomial contraction in every form degree; `CartierEtale` transports it through the specified Frobenius squares. `CechHodge` and `CechCartier` supply the Čech interfaces and independence from local primitive choices. Applications must provide compatible Frobenius-square charts on cover intersections, rather than assuming that arbitrary local Cartier formulas glue.

`FiniteTraceResidue` and `CurveTrace` construct trace from an actual finite separable extension and a two-open residue that kills both chart restrictions. `CartierTrace` proves that Cartier commutes with this trace and residue, yielding \((\mathrm{CT})\) on descended classes. Its invertible-matrix criteria keep the Frobenius semilinearity and the dimensions of relation spaces explicit; invertibility alone does not assert that every listed trace form is non-exact. `ProjectiveResidue` computes projective traces through Artinian reduction when the two chosen homogeneous parameters form a `ProjectiveRegularPair`.

In characteristic zero, `RegularImmersionClass` constructs the local class represented by the wedge of logarithmic differentials of a regular sequence. Invertible transition matrices preserve this class, and excision and purity give a unique global glued class. `ResidueTraceBinding` pairs that class with pullbacks and proves the Künneth pushforward identity \((\mathrm{BT})\). A compatible top trace and an idempotent preserving support and the pairing then extract a nonzero supported eigenvector. The immersion, regularity, transition matrices, residue comparison, and character projector remain application obligations. When the local equations are part of a system of differential coordinates, `RegularImmersionCharts` derives regularity, purity, and overlap compatibility from that hypothesis alone: `atlasFundamentalClass` glues the class from a `DifferentialChart` around each point of the closed subscheme, with no transition matrices supplied.

The certificate and residue framework is due to `benediamond` and the repository authors. These extensions build on `fqlx`'s shared Čech–de Rham constructions and certificate conventions, and were prepared for `kejace` with AI agent assistance. The linked application gives the full mathematical attribution. `RegularImmersionCharts` restates arguments of that application for an arbitrary characteristic-zero field and codimension; it was prepared for `fqlx` with AI assistance (Claude). `CornerFunctional` and `CornerSlant` describe the Künneth pushforward on cochains when the trace on the second factor is a corner functional; they were prepared for `fqlx` with AI assistance (Claude).

Build all modules with:

```bash
lake build \
  HodgeComputer.Constructions.CechDeRham.Core \
  HodgeComputer.Constructions.CechDeRham.Bicomplex \
  HodgeComputer.Constructions.CechDeRham.Local \
  HodgeComputer.Constructions.CechDeRham.Complex \
  HodgeComputer.Constructions.CechDeRham.Operations \
  HodgeComputer.Constructions.CechDeRham.Support \
  HodgeComputer.Constructions.CechDeRham.SupportPair \
  HodgeComputer.Constructions.CechDeRham.SupportPairGlobal \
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
  HodgeComputer.Constructions.CechDeRham.KunnethPushforward \
  HodgeComputer.Constructions.CechDeRham.CechHodge \
  HodgeComputer.Constructions.CechDeRham.CartierPolynomial \
  HodgeComputer.Constructions.CechDeRham.CartierEtale \
  HodgeComputer.Constructions.CechDeRham.CechCartier \
  HodgeComputer.Constructions.CechDeRham.FiniteTraceResidue \
  HodgeComputer.Constructions.CechDeRham.CurveTrace \
  HodgeComputer.Constructions.CechDeRham.CurveTraceRefinement \
  HodgeComputer.Constructions.CechDeRham.IntegralTrace \
  HodgeComputer.Constructions.CechDeRham.LaurentTrace \
  HodgeComputer.Constructions.CechDeRham.LaurentCurveTrace \
  HodgeComputer.Constructions.CechDeRham.LaurentRational \
  HodgeComputer.Constructions.CechDeRham.LaurentComponent \
  HodgeComputer.Constructions.CechDeRham.LaurentRationalCurve \
  HodgeComputer.Constructions.CechDeRham.LaurentResidueBasis \
  HodgeComputer.Constructions.CechDeRham.LaurentTensor \
  HodgeComputer.Constructions.CechDeRham.CartierTrace \
  HodgeComputer.Constructions.CechDeRham.ProjectiveResidue \
  HodgeComputer.Constructions.CechDeRham.RegularImmersionClass \
  HodgeComputer.Constructions.CechDeRham.RegularImmersionCharts \
  HodgeComputer.Constructions.CechDeRham.CornerFunctional \
  HodgeComputer.Constructions.CechDeRham.CornerSlant \
  HodgeComputer.Constructions.CechDeRham.ResidueTraceBinding
```

For independent kernel replay after building, run `lake env leanchecker --verbose` followed by each fully qualified module name above.
