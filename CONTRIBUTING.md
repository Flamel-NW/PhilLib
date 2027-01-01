# Contributing a philosophical argument

Start with a question, a source passage and a serious alternative interpretation. State the assumptions that distinguish the readings. See the [formalization guidelines](FORMALIZATION_GUIDELINES.md) and [worked example](#example). Write code, comments, documentation and diagnostics in English.

- **Report a problem.** Use the [interpretation form](.github/ISSUE_TEMPLATE/interpretation.md) for a passage or model and the [technical form](.github/ISSUE_TEMPLATE/technical.md) for a reproducible failure. Share private reports only through an authorized channel.
- **Add a topic.** Follow the [single-record walkthrough](docs/ContributeTopic.md). It covers the module, its client and one [topic record](catalog/topics/Logic.SuccessorTests.json) for the readings, evidence, semantic boundary and comparison tests.
- **Change an existing topic.** Follow its [registration format](#register-a-reading), [check compatibility](#preserve-imports-and-attribution) and [verify affected callers](#verify-your-changes).

Make claims independently reusable. Put disputed assumptions in fields or parameters. Check for vacuity and explain limitations such as fixed domains, unrestricted predicates or idealized agents. Give each public declaration an English docstring and keep its keyword and name on one line. If introducing a new declaration form, update the [extractor](scripts/Index.lean) and its tests.

## Contribution terms

Follow the [public file boundary](docs/Reproduction.md#public-file-boundary) before staging changes. Configure both local hooks in every clone. Review the contents of newly listed paths and check the staged tree before sharing it.

Submit work you have the right to contribute under the project's [Apache-2.0 license](LICENSE). Unless you explicitly state otherwise, contributions intentionally submitted for inclusion are governed by section 5 of that license. Flag any separate agreement or exception before inclusion so a maintainer can assess it.

For borrowed or adapted material, identify the source, author, edition or revision, affected files, changes, applicable terms, required notices and the basis for including it. Provide a citation and an original explanation when permission to copy is uncertain. Do not attach the full work to establish a reference. Identify any machine assistance. Use a public credit name you are comfortable sharing. Avoid adding personal addresses to project files.

Keep completed review forms, identities and permission records private. Only the fields of a [public attestation](docs/reviews/README.md#public-register) may enter the register after explicit consent. An issue, reproduction or passing test alone grants no approval.

Maintain [project credits](CREDITS.md) and [citation metadata](CITATION.cff) when a credit decision changes. Distinguish authorship of the Lean implementation from attribution of the underlying argument.

## Register a reading

Each theorem belongs to one reading group in its own module. Keep the first fully qualified theorem name as the group key. If it changes, update references together. Register shared [sources](catalog/sources.json) and [theories](catalog/theories.json) once. Cite the edition and locator, provide a distinct reading URL in `textUrl` if available, and index identified [authors](catalog/philosophers.json). Link the guide from the [model notes](docs/Models.md).

For **new topics**, keep group membership and evidence together in the [topic record](docs/ContributeTopic.md). The loader derives the other catalog entries. Include the module in its area entry point and the direct-import client in [PhilLibTest.lean](PhilLibTest.lean). New areas also need an import in [PhilLib.lean](PhilLib.lean). Keep independent approvals separate in the [review register](catalog/reviews.json).

For **centrally registered topics**, update the [module](catalog/modules.json) and [ordered readings](catalog/readings.json) in place. Review the relevant records below when a definition, proof or interpretation changes.

| Record | What to maintain |
| --- | --- |
| [Theory entries](catalog/theories.json) | Associate each group with at least one entry. Give the discipline, title, aliases and next question. An empty group list marks a planned entry. Update [concepts](catalog/concepts.json) and [arguments](catalog/arguments.json) as needed. |
| [Evidence](catalog/checks) | Check each member's assumptions and conclusion. Record the basis, locator, scope and decision to retain, qualify or correct. For internal deductions give the defining assumptions or dependencies. |
| [Follow-up checks](catalog/checks/origins.json) | The loader derives membership from the ordered reading. Record each theorem's origin in [extensions](catalog/origins/extensions.json). Summarize the primary passage for attributed results. Use `context` for background to local deductions. |
| [Fidelity](catalog/fidelity) | For each scoped theory choose a comparison, source basis, locator, finding and concrete rival. Identify access limits. A revision needs a distinct indexed repair within the same entry. |
| [Semantic boundary](catalog/semantics) | Link a definition to a result and explain the assumption and probe. Distinguish a proposed test from a compiled countermodel. |
| [Explicit restrictions](catalog/limits) | For a comparison with proof arguments or a direct subtype carrier, describe the restriction in `analysis` and the change and outcome in `test`. |
| [Implicit assumptions](catalog/implicit) | For other comparisons, choose a definition, field or model. Identify a reachable public `term` and explain its role. |

For either assumption review, link the `probes` to [explicit](scripts/Assumptions.mjs) or [implicit](scripts/Implicit.mjs) tests. Write a short explanation and then `-- probe: id` immediately above the `example`. Reuse a probe when it tests the same condition for several claims. Name refinements in `lemmas`.

Preserve the frozen [primary](catalog/primary-baseline.json), [secondary](catalog/secondary-baseline.json) and [internal](catalog/internal-baseline.json) records. Maintain current [attributions](catalog/attribution) separately and explain any unresolved attribution. For [reassessments](catalog/reassessment), keep the original key, update the current source and strongest rival, and explain any changed assumption. A repair here belongs to another group with a shared topic. Append new readings separately.

## Choose a comparison

Use the [comparison calculus](docs/Interactions.md) for predicates on a common carrier. Prove both directions for `Equivalent`. For `Strict`, prove the implication and provide a positive witness and a countermodel to the converse. For `Conflict` show each side is realizable, and for `Trilemma` show pairwise realizability. Use the [background API](docs/Background.md) for fixed assumptions.

The comparison index reads the outer predicate of the conclusion. Keep ordinary equalities and logical connectives when they express the intended claim. They appear in the [theorem index](docs/Theorems.md).

## Preserve imports and attribution

Import the narrowest dependencies. Keep area entry points free of declarations and respect the [foundation contract](catalog/foundation-contract.json). When changing a definition, exercise its callers and reconsider their readings. A new fingerprint calls for reassessing the evidence under the [review policy](FORMALIZATION_GUIDELINES.md#5-assign-maturity).

Keep the [0.3.0](catalog/api-0.3.0.json) and [0.2.0](catalog/api-0.2.0.json) inventories frozen. Preserve old names and imports with aliases or wrappers when possible. Explain unavoidable breaks with migration examples. For the [world and domain interfaces](docs/Worlds.md), the [migration rule](scripts/Worlds.mjs) applies only to the [listed signatures](catalog/worlds-0.json). Check old and higher universes. Investigate printer changes under both toolchains before revising a contract. See the [compatibility guide](docs/Compatibility.md).

## Verify your changes

The [0.4.0 delta](catalog/api-0.4.0-delta.json) extends the frozen 0.3.0 contract. Keep both files unchanged. Use the [tagged reconstruction](docs/Compatibility.md#verification-and-provenance) to investigate a discrepancy.

Use the pinned toolchain. On Windows, `.\lake.ps1` can replace `lake`. Documentation checks use Node.js 22 or later. Choose checks for the change.

| Change | Local verification |
| --- | --- |
| Lean definitions or proofs | Run `lake build` and `lake test`. Exercise affected [downstream clients](docs/Downstream.md) and run `lake env leanchecker PhilLib` for kernel replay. |
| Indexed declarations or catalog data | Run `lake env lean scripts/Index.lean`, then `node scripts/CheckCatalog.mjs`. Inspect regenerated views. The index updates links and counts in the [case register](docs/CaseRegister.md). Review the scope notes by hand. |
| New topic | Follow the [walkthrough checks](docs/ContributeTopic.md#3-verify-the-contribution). Refresh the README counts after indexing with `node scripts/SyncCounts.mjs --write`. |
| Guides or examples | Check links with `node scripts/CheckPaths.mjs --source` and compile Lean snippets with `lake env node scripts/CheckExamples.mjs`. |
| Optional adapters | Follow the [Mathlib guide](docs/Mathlib.md) for the separate project and its consumer. |

To check existing views without overwriting them, set `PHILLIB_INDEX_ONLY=1` for the index command alone and run `node scripts/BuildDocs.mjs --check`. The [CI workflow](.github/workflows/lean.yml) lists the complete sequence. Follow the [reproduction guide](docs/Reproduction.md) for memory limits, archive fixtures and the public file checks.

## Document a classic case

In the [case records](catalog/case-studies.json), identify the scenario, disputed claim, assumptions, rival, variation and scope. Cite each primary passage with a locator and a paraphrase. Name the focal proofs and at least one indexed comparison. Check each theorem's attribution separately, including converses and realizability witnesses.

In a [case suite](scripts/CaseStudies.mjs) imported by `PhilLibTest`, give each example a short description followed by `-- case: argument-id` directly above `example`. A reviewer still needs to compare the premises and variation with the text.

## Review another argument

Every [argument](catalog/arguments.json) belongs to the classic cases or the [further arguments](catalog/countermodels). In the latter, distinguish the role of the witness from each theorem's origin. Record the edition, locator and access level, the rival, transfer assumptions and failed variation. Explain which assumptions have a necessity proof.

Add a description and `-- argument: argument-id` above an example in the [corresponding suite](scripts/Countermodels.mjs). To claim formal transfer, prove that the witness or obstruction survives on the new carrier. See [witness transfer](docs/WitnessTransfer.md).

## Compare readings across modules

Specify the projections, common cases and preservation laws. See [alignment](docs/Alignment.md) for different model classes. In a [matrix suite](PhilLibTest/MatrixScope.lean) supply the panel identifier, title, scope, limit and positions. Give one compiled comparison per unordered pair on that background.

Record related results and a further question in the [matrix catalog](catalog/matrix.json). Use `open` for a question within the model and `unaligned` for a missing translation. Register a [variation](catalog/extensions) separately with its bridge, result and limit. Pair it with a described `-- extension: panel-id` example in the matching `PhilLibTest/Extensions*.lean` suite. The [matrix check](scripts/CheckMatrix.mjs) verifies both orientations, witnesses and navigation.

## Review a repeated name

Compare definitions, binder order, interpretation and model fields. In [vocabulary](catalog/vocabulary) record qualified names, a [policy](docs/Vocabulary.md#how-to-use-the-readings), a distinction and the comparison condition. For each mixed group and conversion or loss claim, explain the scope and add a `-- vocabulary: ShortName` example in the matching `PhilLibTest/Names*.lean` suite. Recheck the group and its consumers before updating a fingerprint.

## Reproduce a private snapshot

Run `lake env node scripts/Reproduce.mjs` from the root. Verify the printed directory with `node scripts/CheckReceipt.mjs .lake/replication-<id>` using the same revision. Both snapshot modes exclude unpublished files. The [reproduction guide](docs/Reproduction.md#clean-build) explains the receipt, scope and separate distribution preview.

When changing a [finite model check](docs/PilotData.md), update the enumerator and explain how the bounded cases relate to the quantified claim. Enumeration alone cannot establish the general result.

## Example

In [selection semantics](PhilLib/Logic/Counterfactual.lean), conditional excluded middle for all consequent predicates requires at most one selected world. Existence gives uniqueness. The [workshop](docs/Workshop.md) tests ties and empty selections. [Truth tracking](PhilLib/Epistemology/Tracking.lean) and [dyadic obligations](PhilLib/Ethics/Obligation.lean) reuse selection with different interpretations of the ranking.
