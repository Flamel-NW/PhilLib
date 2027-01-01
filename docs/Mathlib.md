# Mathlib compatibility assessment

[Core toolchain](../lean-toolchain) · [Lake configuration](../lakefile.toml) · [Dependency manifest](../lake-manifest.json) · [Verification](../CONTRIBUTING.md)

## Optional integration for 0.4.0

The root package and [ordinary downstream projects](Downstream.md) use Lean and Std alone. The [separate Lake project](../examples/Mathlib/lakefile.toml) depends on the local PhilLib path and [Mathlib v4.37.1](https://github.com/leanprover-community/mathlib4/tree/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf). Its [manifest](../examples/Mathlib/lake-manifest.json) locks commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` and all transitive Git revisions. Both packages use Lean 4.37.1. No external sources or cache files are bundled.

### Choose an interface

Use the following dependency from a project alongside a local copy of PhilLib 0.4.0 named `PhilLib`. Keep the directory structure intact so the bridge can resolve its relative dependency on the core.

```toml
[[require]]
name = "PhilLibMathlib"
path = "../PhilLib/examples/Mathlib"
```

Import `PhilLibMathlib` for both interfaces or select a narrow module below. These are local mathematical translations. They make no historical attribution or claim of independent philosophical review.

- [PhilLibMathlib.Models](../examples/Mathlib/PhilLibMathlib/Models.lean) maps a reading to the set of models satisfying it on the **same carrier**. Implication becomes inclusion. Equivalence gives set equality. A counterexample is a member of a directed difference. In `strict_iff_ssubset`, the stronger set must also be nonempty. The [client](../examples/Mathlib/PhilLibMathlibTest/Models.lean) uses the confirmation table theorem and shows why the empty set defeats a converse based on proper inclusion alone. Consequence and adding a premise reuse the [satisfaction interface](../PhilLib/Foundations/Semantics.lean). Extensional equality settles neither synonymy nor derivability.
- [PhilLibMathlib.Parthood](../examples/Mathlib/PhilLibMathlib/Parthood.lean) gives `Part P h` a partial order using exactly the relation `P` and its parthood proof `h`. The carrier remains in `Type` as in [PhilLib.Mereology](../PhilLib/Metaphysics/Mereology.lean). Conversely, `parthoodOfOrder` recovers the structural laws from a supplied order. Proper parts use nonidentity. Overlap means a common lower bound, including a bottom element when present. The fusion clause transports in both directions without assuming that fusions exist. The [client](../examples/Mathlib/PhilLibMathlibTest/Parthood.lean) retains the two-element countermodel to supplementation, tests simultaneous opposite orders, and requires strong supplementation for the library's fusion uniqueness proof.

### Reproduce the checks

Run from `examples/Mathlib` with the pinned toolchain. The first use needs Git and network access. Use the checked-in manifest. For just the two interfaces and their tests, start with the smaller cache.

```sh
lake exe cache get Mathlib.Data.Set.Basic Mathlib.Order.Defs.PartialOrder
lake build
lake test
```

For the full [CI job](../.github/workflows/lean.yml), use the complete cache and compile both orders in fresh Lean processes. The independent client check also needs Node.js.

```sh
lake exe cache get
lake build
lake test
node ../../scripts/CheckMathlibConsumer.mjs
lake env lean -DwarningAsError=true -DautoImplicit=false PhilLibFirst.lean
lake env lean -DwarningAsError=true -DautoImplicit=false MathlibFirst.lean
```

The [independent client](../scripts/CheckMathlibConsumer.mjs) creates a temporary Lake project under `.lake` with only the documented adapter dependency, adjusting the relative path for that location. It checks the cached Git origins and revisions before reusing `.lake/packages` offline. Starting with no client manifest, Lake must resolve the local adapter and core and inherit every locked Git revision. The client imports only `PhilLibMathlib`. It combines both interfaces with [`Fusion.part_iff`](../PhilLib/Metaphysics/Mereology.lean) to prove equality of two sets of upper bounds. The argument assumes strong supplementation and a specified fusion.

The [test driver](../examples/Mathlib/PhilLibMathlibTest.lean) checks transitive axioms against the core allowlist. [PhilLib first](../examples/Mathlib/PhilLibFirst.lean) tests set notation and strict implication. [Mathlib first](../examples/Mathlib/MathlibFirst.lean) tests order inference and a qualified theorem. These probes passed without a notation or instance conflict. Use qualified names when opening multiple namespaces. The probes do not cover arbitrary local notation or instances.

PhilLib uses classic Lean imports. Lean 4.37.1 rejects a `module` file that imports these classic modules. The adapter declares `allowNonModules = true` locally to acknowledge the mixed imports to Lake. Lean warnings still fail the build. The [offline policy check](../scripts/CheckMathlib.mjs) checks the pins and import boundaries without fetching Mathlib. Review both lockfiles, the compiler and the [release baseline](Compatibility.md) together before changing versions.

### Local measurement

One Windows x86-64 run used Lean 4.37.1, three Lean workers for the timed builds and a workspace-local `MATHLIB_CACHE_DIR`. The source checkout was already resolved. Cache sizes below sum compressed `.ltar` files and exclude unpacked objects. The first retrieval includes building the cache tool. The second extends the first. These are observations on a shared machine, with other validation running during downloads and import tests.

| Operation | Wall time | Observation |
| --- | ---: | --- |
| Minimal cache retrieval | 98.4 s | 357 files, 37,978,610 bytes |
| Extend to full cache | 231.5 s | 9,211 files total, 482,608,812 bytes |
| Cold adapter build and test | 6.54 s + 6.28 s | Empty adapter build directory, compiled dependencies and PhilLib available |
| Warm adapter build and test | 3.34 s + 3.50 s | Same inputs and existing build directory |
| Both root imports | 102.65 s then 10.54 s | PhilLib first, then Mathlib first in a separate process |

The second import benefited from previously read files. These measurements do not establish a faster order. Keep the cost of this integration outside the default library and its offline tests.

## Further candidates

| Existing types | Mathlib candidate | First compatibility test |
| --- | --- | --- |
| [Confirmation tables](../PhilLib/Science/Confirmation.lean) and [common priors](../PhilLib/Epistemology/Agreement.lean) | [Probability mass functions](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Probability/ProbabilityMassFunction/Basic.html) | Normalize counts with an explicitly positive total. Show that the sign of the conditional update agrees with the existing cross-product criterion under positive evidence mass. Test the zero-evidence boundary separately. |
| [Monadic sentences](../PhilLib/Language/DescriptionSyntax.lean) | [First-order semantics](https://leanprover-community.github.io/mathlib4_docs/Mathlib/ModelTheory/Semantics.html) | Map unary symbols and equality into the larger syntax. Prove preservation by induction on the binding structure. Track the treatment of empty domains. |
| [Grounding](../PhilLib/Metaphysics/Grounding.lean) | [Order definitions](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Order/Defs/PartialOrder.html) | State the direction and strictness of the dependency relation. Check well-foundedness independently. |
| [Social rankings](../PhilLib/Ethics/SocialChoice.lean) | Finite sets and orders | Preserve the distinction between a total individual order and a social relation that may cycle. A global instance on outcomes would conflate the different voters. |

Each extension needs a preservation theorem, a boundary test and a client that uses an existing proof. Recheck the smallest imports and the cost of the extra dependencies.
