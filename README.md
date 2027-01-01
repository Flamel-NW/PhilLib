# PhilLib · Analytic philosophy in Lean 4

**0.5.0** · [Release notes](https://github.com/Flamel-NW/PhilLib/releases/tag/0.5.0) · [API](docs/API.md) · [Theorems](docs/Theorems.md) · [Models](docs/Models.md) · [Contributing](CONTRIBUTING.md)

Does conditional excluded middle require the selection of a unique world? What happens if the selector can return none? PhilLib provides Lean definitions, proofs and countermodels for questions like these. [Xiuyuan Zheng](CREDITS.md) founded the project.

<!-- phillib-counts -->
**219 topic modules · 2115 named theorems**
<!-- /phillib-counts -->

## First steps

- **Use PhilLib in Lean.** [Install the dependency](#use-phillib-in-another-project), then [try the proofs below](#try-composing-results). To work from source, [build and test the release](#build-and-test).
- **Study an argument.** Follow the [selection example](docs/Workshop.md) from a source passage to a proof, a rival reading and a countermodel. For other questions, browse the [theory register](docs/Theories.md).
- **Explore a tie.** In the [alarm example](docs/CounterfactualTies.md), both ways to break a tie make a disjunction true, yet neither disjunct wins throughout. [Change the choices](examples/Downstream/Downstream/Resolutions.lean) or [change the language](docs/LogicCompletion.md#can-a-nested-conditional-expose-a-tie-without-a-new-letter).
- **Reuse a proof.** [Find a declaration](#find-and-reuse-a-declaration), choose a [direct import](docs/Imports.md) and check the hypotheses against your model.

## What has been checked?

Lean checks deductions under the stated definitions and assumptions. All topic modules are [Documented](FORMALIZATION_GUIDELINES.md#5-assign-maturity). The [review register](docs/Audit.md) records no independent approvals. Coverage is selective.

The project made extensive use of AI assistance in development, formalization, testing and documentation. **Philosophical interpretations and source attributions have not undergone comprehensive independent human review.** If you dispute a reading, [report it in prose](.github/ISSUE_TEMPLATE/interpretation.md) with the declaration, passage and assumption at issue. See the [review guide](docs/ReviewGuide.md).

## Use PhilLib in another project

The core uses only the standard library bundled with [Lean 4.37.1](https://github.com/leanprover/lean4/releases/tag/v4.37.1). [Mathlib adapters](docs/Mathlib.md) are optional. To use PhilLib 0.5.0 in a project with the same Lean version, add this block to `lakefile.toml`.

```toml
[[require]]
name = "PhilLib"
git = "https://github.com/Flamel-NW/PhilLib.git"
rev = "0.5.0"
```

For a local checkout or extracted [source archive](https://github.com/Flamel-NW/PhilLib/releases/tag/0.5.0), use a path dependency instead. Adjust the path relative to your project.

```toml
[[require]]
name = "PhilLib"
path = "../PhilLib"
```

Run `lake update` and `lake build` in your project. Lake creates Git checkouts automatically with Git's default SHA-1 format. Import a single topic, an area such as `PhilLib.Epistemology`, shared tools from `PhilLib.Foundations` or the full library with `import PhilLib`.

**Upgrading from the original SHA-256 repository?** Save local changes and move the old `.lake/packages/PhilLib` checkout aside. Remove the earlier Git initialization step from setup and CI. Run `lake update PhilLib` and `lake build`. Include the refreshed `lake-manifest.json` if you track it. For a standalone clone, use a fresh directory. See the [migration record](CHANGELOG.md#repository-migration).

## Find and reuse a declaration

Open the [declaration finder](docs/Finder.html) locally and press `/` to search by name, type, theory or author. Choose **Copy import + #check** to try the result in Lean. On GitHub use the [API index](docs/API.md).

For example, [conditional excluded middle](docs/Finder.html#PhilLib.Counterfactual.cem_iff_atMostOne) holds for all consequent predicates exactly when the selector picks **at most one** world. The [empty selection](docs/Workshop.md#2-reuse-a-proof-and-exhibit-the-lost-witness) satisfies this condition. A uniqueness claim also needs existence. See the [proof reuse guide](docs/Reuse.md), [semantic interfaces](docs/Interfaces.md) and [compatibility contract](docs/Compatibility.md).

## Try composing results

In the same three-world model, strict implication entails the ranked reading, which entails the material reading. Composing the two strict comparisons supplies a counterexample to the reverse implication.

```lean
import PhilLib.Logic.Conditionals
import PhilLib.Ethics.Dilemmas

open PhilLib PhilLib.Comparison PhilLib.Counterfactual

example : ¬ Implies (Material (W := Option Bool)) Universal :=
  not_implies_iff.mpr (ThreeWorlds.strict_to_ranked.trans
    ThreeWorlds.ranked_to_material).converseFails

example : Conflict (fun o : Deontic.Code Bool => Deontic.Can o ∧ Deontic.Agglomerates o)
    Deontic.Dilemma :=
  Deontic.dilemma_trilemma.combine

example : Strict (fun o : Deontic.Code Bool => Deontic.Can o ∧ Deontic.Agglomerates o)
    Deontic.Can := by
  have t := Deontic.dilemma_trilemma
  obtain ⟨o, can, dilemma⟩ := t.pr
  apply (Equivalent.strict_conj_iff (Q := Deontic.Agglomerates) (fun _ => Iff.rfl)).mpr
  exact ⟨⟨o, can, fun closed => t.impossible o can closed dilemma⟩, t.pq⟩
```

The second proof combines ability and closure under conjunction into one side of a conflict with dilemmas. The third uses the same trilemma to show that adding closure strictly narrows the class of codes satisfying the ability condition. The dilemma witness defeats the converse, and `t.pq` supplies a surviving code. See [more examples](PhilLibTest/Comparisons.lean) or build the [workshop](examples/Workshop/README.md).

## Start with a question

| Question | Where to look |
| --- | --- |
| Which claims come from a source? | Compare the [bibliography](docs/Bibliography.md), [theorem attributions](docs/Derivations.md) and [rival readings](docs/SourceReview.md). |
| Which assumptions matter? | Inspect [explicit restrictions](docs/Assumptions.md), [implicit commitments](docs/Implicit.md) and [semantic boundaries](docs/SemanticAudit.md). |
| Does the example survive a change of model? | Compare [classic cases](docs/CaseFidelity.md), [further counterexamples](docs/Countermodels.md) and [witness transfer](docs/WitnessTransfer.md). |
| Can two modules share a term but disagree? | Compare [definitions](docs/Vocabulary.md) and [translations](docs/Alignment.md). |
| How can a conclusion change? | Vary a premise in the [worked cases](docs/Pilots.md) on belief, raven confirmation, personal identity and individual rights. |

## Explore the comparisons

On GitHub, browse the [comparison index](docs/Comparisons.md) or [matrices](docs/Matrix.md). Locally, filter the [explorer](docs/Explorer.html) by relation, compare [alternative assumptions](docs/Matrix.html), or inspect the [proof graph](docs/Graph.html). A dependency records the use of a theorem. Read the [comparison statement](docs/Interactions.md) to see what actually follows between positions.

## Build and test

Install Elan and Git. The [toolchain file](lean-toolchain) pins Lean. If you already have the source, start at `lake build` in the project directory.

```sh
git clone --branch 0.5.0 --depth 1 https://github.com/Flamel-NW/PhilLib.git PhilLib
cd PhilLib
lake build
lake test
lake env leanchecker PhilLib
```

On Windows, replace `lake` with `.\lake.ps1` to use the local toolchain in `.tools/lean-4.37.1-windows/bin` when present. The wrapper otherwise uses Lake on the system path.

## Verification and scope

The [axiom audit](PhilLibTest/Audit.lean) checks transitive dependencies of all imported library declarations, including generated ones. It permits only `propext`, `Classical.choice` and `Quot.sound`. The Lean library requires no JavaScript. [Documentation checks](CONTRIBUTING.md#verify-your-changes) use Node.js 22 or later with no extra packages. See also [downstream tests](docs/Downstream.md) and [reproduction](docs/Reproduction.md).

## License and citation

PhilLib's own contributions use [Apache-2.0](LICENSE). See [credits and third-party scope](CREDITS.md) and [citation metadata](CITATION.cff). Cite **Xiuyuan Zheng** as the software author. Include Flamel-NW/PhilLib, the exact release or source revision, the import and the fully qualified declaration. Cite the original philosophical work separately.
