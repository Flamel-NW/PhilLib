# Public API compatibility

[API](API.md) · [Theorems](Theorems.md) · [Imports](Imports.md) · [Workshop](Workshop.md)

PhilLib checks two release contracts compiled with Lean 4.37.1.
The [0.3.0 inventory](../catalog/api-0.3.0.json) records 3,852 authored names
at commit `d9d644d68667432e27271707f897a83d701dc04d`, including 2,072 theorems.
The [0.4.0 delta](../catalog/api-0.4.0-delta.json) adds 19 theorems and two
definitions at commit `115eebf6c836bfc5cc70ddfda61039d7188f6ae9`.
Both tags have the same generated interfaces and import lists across the root,
17 entry points and 216 topic modules. Later versions may add declarations
and modules.

## What a caller can check

| Inventory | Coverage through 0.4.0 | Contract |
| --- | --- | --- |
| `public` | 3,873 authored names, including 2,091 theorems | Fully qualified name, defining module, source kind and normalized explicit signature |
| `generated` | 4,158 distinct names in 4,174 module/name pairs | Each provider, name, kind and normalized explicit signature |
| `imports` | 234 compiled modules | Every old path must still reach all its former PhilLib dependencies, directly or transitively |

The [extractor](../scripts/Index.lean) reads the compiled constants, module
imports and compiler version. It uses the source keyword to distinguish a
definition from an abbreviation or a structure from an inductive type.
Lean prints explicit arguments, full names and proof terms. The comparison
collapses whitespace and retains the printed binder names, order, implicit
arguments, universe parameters and result types.

Short-name access is checked separately. For each authored declaration the
extractor queries `Lean.isProtected` in the compiled environment. The 0.3.0
tag has no protected authored names. The sole later exception is
`PhilLib.Language.PartialDesignation.Realizes`. Both the ordinary index build
and the tagged reconstruction check this rule without changing either frozen
inventory. Review any new exception with a caller that opens the relevant
namespaces.

The additional inventory includes 435 constructors, 570 projections, 243
recursors and 25 registered instances. It records constructor and projection
positions and instance priorities. Lean may generate the same equation or
congruence lemma in multiple modules. For example,
`PhilLib.Comparison.Equivalent.eq_1` appears in three modules. Checking only
the root could hide a loss at one of these imports. Private and underscore
internal names, compiler matchers and their auxiliaries are outside the
signature contract. The [axiom audit](../PhilLibTest/Audit.lean) still
checks all constants.

The [0.2.0 baseline](../catalog/api-0.2.0.json), the
[foundation contract](../catalog/foundation-contract.json) and the
[former world signatures](../catalog/worlds-0.json) remain separate.
The world generalization exception applies only to the older signatures.
The [universe tests](../scripts/CheckUniverses.mjs) also elaborate old call
sites and larger specializations. Both the 0.3.0 and 0.4.0 comparisons
use the recorded signatures without this rewrite.

## Verification and provenance

Run these commands at the repository root with the pinned toolchain and Node.
The ordinary checks work without Git or a network connection.

```sh
lake build
lake env lean scripts/Index.lean
node scripts/BuildDocs.mjs --check
node scripts/CheckCatalog.mjs
lake env node scripts/CheckUniverses.mjs
```

The indexer writes the current authored, generated and import inventories to
`.lake` and rebuilds the documentation. The [comparison](../scripts/Compatibility.mjs)
checks the digests of the frozen 0.3.0 inventory and the 0.4.0 delta.
The delta can only add new names. Its `sha256` field covers the complete
0.4.0 inventory, including tag, commit, toolchain, sorted authored names,
generated names by provider and imports, serialized with `JSON.stringify`.
The [regression suite](../scripts/CheckCatalog.mjs)
mutates copies in memory to check missing names, changed binders and universes,
changed ownership, missing generated interfaces, lost imports and toolchain
drift. It also accepts additions and an equivalent transitive import.

For an independent reconstruction, use a Git checkout with both local tags
and make Git, tar, Node and the pinned Lean toolchain available on the
executable path.

```sh
node scripts/CheckBaseline.mjs
```

The [reproduction script](../scripts/CheckBaseline.mjs) verifies each tag's
commit and builds its Lean package in a separate directory under `.lake`
using the current extractor with inherited Lean search paths cleared.
It reproduces the 0.3.0 inventory, checks the 0.4.0 build against it and
extracts the added names. It compares both candidate files with their frozen
counterparts after line-ending normalization and checks that the reconstructed
0.4.0 inventory matches the complete tagged build. This offline check leaves
both tracked contracts untouched.

### Earlier tag correspondence

The [0.2.0 inventory](../catalog/api-0.2.0.json) retains historical identifier
`ae48bc5a3a2365f379372be4707b73b07894aa0abd8f50929b0f0d845d34a575`.
The local tag `0.2.0` used for verification resolved to commit
`40bc0654c0211ba6d3f70114dc58a5eb1ec8837e`, with `PhilLib/` tree
`3021bfd722efc53d9d6bc1246fa721ea1d0a4b9f`. An isolated Lean 4.37.1 build
used the authored-declaration extractor without the later comparison matrix
renderer. All 862 names matched in defining module, kind and normalized
explicit signature, with no missing or additional entries. This establishes
agreement of the recorded interfaces only. Git object identity and bytewise
source equality remain unverified.

## Using the additional results

The 19 theorems and two definitions added in 0.4.0 use existing modules.
That release preserved all earlier definitions, import paths and declaration
types. Rebuild dependents to pick up the new proofs.

- Keep `Credence.mixture_iff` for coherent books. Its prior coherence argument still accepts `hb :=`. Use [the directional rules](KnowledgeDepth.md) when the available data establish only a partition split or one cancellation factor.
- Keep `Mereology.strong_iff` on partial orders. Use `Mereology.overlap_recovery_iff` when transitivity itself is at issue or antisymmetry is unavailable.
- The [common-witness lemmas](Reuse.md#one-witness-for-every-case) apply to relations. Pass through the interpretation of the formulas first. On a restricted model class check both witnesses before transferring strictness.
- Keep `Counterfactual.cemFor_equivalent` for arbitrary selectors. With [one fixed ranking](LogicCompletion.md#which-tests-expose-a-tie-between-closest-worlds), `closest_single_iff` only requires separating ties in the specified region.
- For a fixed prior, call [`u.change_iff`](EpistemologyCompletion.md#when-can-evidence-be-replaced) on an existing update proof `u`. The earlier `order_independent` compares successive updates, a different question.
- Use [`Fusion.part_iff`](MetaphysicsCompletion.md#when-is-a-least-upper-bound-a-fusion) with an existing fusion. If only a least upper bound is known, `exists_fusion_iff_covered` identifies the remaining existence obligation.
- Under [partial designation](LanguageCompletion.md#what-survives-when-a-report-omits-a-name), `TotalAt` checks one accessible row. Use `Language.PartialDesignation.Realizes` for report values and `ChineseRoom.Realizes` for program compliance. The [vocabulary entry](Vocabulary.md#name-Realizes) gives their limited connection.

The [downstream clients](Downstream.md) exercise both old and new calls. The refinements to the source notes do not change which models satisfy the predicates.

### Short names and reduction

Opening both `PhilLib.ChineseRoom` and `PhilLib.Language.PartialDesignation` still
allows `def compliance := Realizes` to infer the original program predicate.
The new report predicate is protected. In code using an earlier development
snapshot, qualify the report predicate as `PhilLib.Language.PartialDesignation.Realizes`,
as in the [report client](../examples/Downstream/Downstream/Reports.lean).
This only changes short-name lookup. Its defining equation is unchanged.

When opening the new namespaces `PhilLib.Credence.Update` or
`PhilLib.Mereology.Fusion` alongside other theories, use `u.certain_iff` and
`f.part_iff` on the corresponding proofs or qualify the theorem names.
The [short-name clients](../PhilLibTest/NamesMiddle.lean) also exercise the
existing lottery, uptake and causal membership calls with their usual opens.
No 0.3.0 declaration needs a replacement. Factoring proofs through existing
interfaces changes theorem dependencies without changing how earlier
definitions reduce.

## Limits and maintenance

A signature can stay the same while a definition changes its extension.
The comparison cannot certify definitional equality, simplifier behavior,
proof strategies, interpretive fidelity or every possible elaboration context.
Preserve concrete client proofs, counterexamples, witness requirements and
source notes. A passing check grants no independent review status.

On a failure, reproduce the affected direct import first. Keep the old name
and module through a compatible wrapper when possible. For a disputed reading,
add an explicitly labeled variant and show where the conclusions diverge.
Document unavoidable breaks and migration examples for review. Investigate
printer changes under both compilers before changing a toolchain. Never
replace the release inventory with output from the development tree.
