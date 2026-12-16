# Fermat cover and moving-conic family

This library provides the sixth-root Fermat cover \(T^6 = Y_0^6 + Y_2^6\), weighted quotient, anchored moving-conic family, deck-character trace vanishing, and certificate assembly for the two coupled sextics parameterized by `FermatCover.Coupling`:

- `Coupling.split`:
  \[
  F = X_0^6 + X_1^6 + X_2^6 + Y_0^6 + Y_1^6 + Y_2^6 + X_0^3 X_1 Y_0 Y_1 + X_1^3 X_2 Y_1 Y_2,
  \]
- `Coupling.paired`:
  \[
  F = X_0^6 + X_1^6 + X_2^6 + Y_0^6 + Y_1^6 + Y_2^6 + X_0^3 X_1 Y_0 Y_1 + X_1^3 X_2 Y_0 Y_1.
  \]

The general-purpose residue calculus, polynomial normals, Piola transport, normalized trace descent, and homogeneous clearing modules live in [`ResidueCalculus`](../ResidueCalculus/README.md).

## Entry points

- `FermatBase.lean`: `Coupling`, `weightedHypersurface`, `physicalPolynomial`, `physicalSextic`, and irreducibility / homogeneity lemmas.
- `ConicSeed.lean` & `SplitSeed.lean`: the abstract `Seed.ConicSeed c` interface and `Seed.exists_split_seed` for `Coupling.split` (while `Coupling.paired` seeds live in the application folder).
- `ConicResidue.lean`: `Conic.conic_target_residue_solution` solves the quotient residue equation for every polynomial source and any `ConicSeed c`.
- `CoverDeck.lean`: deck automorphism and trace vanishing for `T⁻⁴`, `T⁻²`, and `T²` (`commonCover_trace_inverse_fourth`, `commonCover_trace_inverse_square`, `commonCover_trace_square`).
- `GeneralizedCover.lean`: `FermatCover.certificate_of_source_pair` converts a homogeneous degree-6 target on `physicalSextic c` into a certificate from a `ConicSeed c`, a quotient-source identity, its normal-derivative identity, and a trace-zero correction.

## Maintenance and credit

Shared changes belong in a maintenance PR; individual solve PRs only add their instance-specific files (or new companion library modules when strictly scoped per `formal/LEAN_GUIDELINES.md`). Recheck affected accepted proofs and preserve their original attribution.

The Fermat-cover and moving-conic construction is due to `fqlx` (from the accepted [holdout proof](../../../../../data/holdout/solution.md), with OpenAI ChatGPT assistance and the collaborators acknowledged there). The target-parameterized assembly and additional trace characters were prepared with OpenAI Codex assistance for `benediamond`. The paired-coupling specialization (`Coupling.paired`) was adapted from `fqlx`'s proof with Claude Code assistance for `DiamondJM` ([`one-reflection-y2-sector`](../../../../../data/one-reflection-y2-sector/solution.md)).

From `formal/lean`, build the public entry points with:

```sh
lake build HodgeComputer.Constructions.FermatCover.GeneralizedCover HodgeComputer.Constructions.FermatCover.SplitSeed
```
