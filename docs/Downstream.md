# Testing PhilLib from another Lake project

[Installation](../README.md#use-phillib-in-another-project) · [Import map](Imports.md) · [Workshop](Workshop.md) · [Optional Mathlib integration](Mathlib.md)

The [Downstream package](../examples/Downstream/lakefile.toml) is a small caller of the public
library. Its only dependency is the local PhilLib checkout. Use the pinned [Lean toolchain](../lean-toolchain).
From `examples/Downstream` run

```sh
lake update
lake build
```

Each client builds in its own module with implicit variables disabled and warnings treated as
errors. The [entry point](../examples/Downstream/Downstream.lean) imports all nine.

| Import | What the client tests |
| --- | --- |
| [PhilLib.Foundations](../examples/Downstream/Downstream/Foundations.lean) | Apply `strict_iff_hits` to restricted interpretation tables. Losing either witness defeats strictness. Even an empty presentation preserves implication. Test the single-utterance case using `uniform_strict_iff`. |
| [PhilLib.Logic.Quantified](../examples/Downstream/Downstream/Quantified.lean) | Apply the Barcan results with named arguments and different universe levels for worlds and individuals in each order. Growth along a single edge suffices to refute one schema. |
| [PhilLib.Ethics](../examples/Downstream/Downstream/Ethics.lean) | Use a constructor, projection and record update to change a controller's unused branch. Actual nonintervention survives while an alternative action becomes available. |
| [PhilLib](../examples/Downstream/Downstream/Root.lean) | Test conflict under restricted responsibility rules. Derive transitivity from overlap recovery. Use separate directions of the price calculation and check the older coherent interface with a named argument. |
| [PhilLib.Logic.SelectionMaps](../examples/Downstream/Downstream/Ties.lean) | Hold a tie fixed and vary the tests. Recover uniqueness on nonempty inputs when equal-rank alternatives can be distinguished. |
| [PhilLib.Language.CounterfactualTies](../examples/Downstream/Downstream/Resolutions.lean) | Resolve the same tie two ways. Test supertruth of a disjunction, failure of negation exchange and the loss of coverage after fixing one choice. |
| [PhilLib.Epistemology.Conditionalization](../examples/Downstream/Downstream/Evidence.lean) | Refine evidence under a fixed prior. Separate agreement on one forecast from agreement of all posterior prices. |
| [PhilLib.Metaphysics.Mereology](../examples/Downstream/Downstream/Fusion.lean) | Compare two orders on the same objects. Check when a least upper bound is the unique fusion of a given collection. |
| [PhilLib.Language.PartialDesignation](../examples/Downstream/Downstream/Reports.lean) | Fix a context and translate reports into a record with a missing name. Compare guarded and required designation. |

These deductions use the library's stated readings. For instance, the ethical example leaves
open whether acting without actual intervention suffices for responsibility. The
[Workshop](../examples/Workshop/README.md) tests competing readings in a separate project.
Both projects are maintained in this repository and have no independent review status.

## Repeat the clean check

Run from the PhilLib root with Node.js 22 or later and the pinned toolchain on the path.

```sh
lake env node scripts/CheckDownstream.mjs
```

On Windows the [local wrapper](../lake.ps1) also supports
`./lake.ps1 env node scripts/CheckDownstream.mjs`.
The [runner](../scripts/CheckDownstream.mjs) creates fresh sibling directories under
`.lake/downstream-*`. It copies the core Lean sources, package files and toolchain pin,
leaving out the test tree, optional packages and build products. It clears inherited Lean
search paths, disables the Lake artifact cache and relocates the client's path dependency
to `../PhilLib`. It compares the newly resolved manifest with the
[checked-in manifest](../examples/Downstream/lake-manifest.json) after adjusting that path.

The runner builds the consumer, compiles the README Lean examples in its environment and
checks eight import boundaries, including separation of the original selection tests, the resolution bridge and CK syntax. Each negative test
requires the expected unknown-identifier diagnostic for that name. An unrelated compiler
failure fails the test. The runner removes a successful temporary build and prints the
staging path at startup for diagnosing failures. Set `LEAN_NUM_THREADS` to override the
default of two workers on memory-constrained machines.

For a new regression, start with the smallest client that reproduces the failure. Keep
each import boundary explicit and include a proof that exercises the relevant assumptions.
Update the entry point and the runner's client list together. A successful local path
build covers the checked-out sources. Installation from a remote tag requires a separate
check of that revision.
