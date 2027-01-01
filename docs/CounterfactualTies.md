# What does a tie settle?

[Models](Models.md#2-stalnaker-lewis-and-conditional-excluded-middle) · [Lean definitions and proofs](../PhilLib/Language/CounterfactualTies.lean) · [Direct tests](../PhilLibTest/Language/CounterfactualTies.lean) · [Lake client](../examples/Downstream/Downstream/Resolutions.lean)

Suppose the two closest changes to a system are equally plausible. One would set off an alarm. The other would be silent. Can we affirm the disjunction “If the system changed, the alarm would sound, or if the system changed, the alarm would stay silent”?

| Resolution | If changed, audible | If changed, silent | Disjunction under this resolution |
| --- | --- | --- | --- |
| Choose the audible change | True | False | True |
| Choose the silent change | False | True | True |

Read down the last column. The disjunction holds under every resolution. Now read down each of the first two verdict columns. Neither conditional holds under every resolution. In particular, failure to establish the first conditional does not establish the second.

## Two readings of the same tie

[Lewis (1973), pp. 421–423](Bibliography.md#lewis-comparative-1973) considers the supposition that Bizet and Verdi were compatriots. A closest French alternative and a closest Italian alternative can disagree about whether both would have been French. **Analysis 2** tests each conditional at all closest antecedent worlds. In the split case each conditional is false, so their ordinary disjunction is false. **Analysis 1½** resolves the tie one way at a time and then tests the whole sentence across resolutions. Each conditional has a gap and the disjunction is supertrue. This is a comparison of readings Lewis discusses. The alarm example and the general criteria below are local deductions.

The comparison fixes an evaluation world `w`, an antecedent `p` and a predicate `q` on worlds. Write `S x` for `s w p x`. In each resolution `r`, evaluate both occurrences of the conditional using the same selected world `pick r`. If the first occurrence could use the silent change and the second the audible change, both disjuncts could fail. A single fixed choice would instead make one disjunct true without showing that all possible choices agree.

## Which resolutions count?

[Resolves](../PhilLib/Language/CounterfactualTies.lean) requires the image of `pick` to equal the row `S`. Several resolutions can choose the same world. The projection from the subtype of selected worlds supplies a canonical family (`resolves_subtype`).

| What transfers for every consequent? | Exact condition | Test that forces it |
| --- | --- | --- |
| Truth throughout the row implies truth at every pick | Every pick belongs to the row | Take row membership as the consequent |
| Truth at every pick implies truth throughout the row | Every member of the row occurs as a pick | Take membership in the image as the consequent |

The two implications are `would_to_all_iff` and `all_to_would_iff`. The first survives omission of a candidate, the second survives adding an outsider. By `resolves_iff` the two together characterize exact representation. Here is how a caller can reuse the second direction for a particular consequent.

```lean
import PhilLib.Language.CounterfactualTies

open PhilLib PhilLib.Counterfactual

example {W R : Type} {s : Selection W} {w : W} {p q : Intension W}
    {pick : R → W} (cover : ∀ x, s w p x → ∃ r, pick r = x)
    (each : ∀ r, q (pick r)) : Would s p q w :=
  (all_to_would_iff s w p pick).mpr cover q each
```

A restricted language can lack either membership test. With the alarm as the only test, the pair and the silent change alone both reject universal audibility. The test distinguishes the worlds but misses the deletion. Adding silence exposes it. Over arbitrary rows and competing images, `resolves_for_iff` identifies the required condition with [recovery from necessity reports](SuccessorTests.md). The proof represents a competing row by its subtype. A fixed small supply of indices could rule out that construction.

## Where does the negation go?

For `A r := q (pick r)`, the two components of `Vagueness.support A` record unanimity for and against the conditional. Given exact representation, `Resolves.support_iff` identifies these with `Would s p q w` and `Would s p (fun x => ¬ q x) w`. Compare three tests.

| Test | Reading |
| --- | --- |
| `∀ r, A r ∨ ¬ A r` | The whole disjunction is supertrue by classical excluded middle at each resolution. |
| `(∀ r, A r) ∨ (∀ r, ¬ A r)` | One fixed disjunct wins throughout. This has the positive support computed by `KleeneOr`. |
| `¬ (∀ r, A r)` | The first conditional lacks positive support. A split suffices. |

`Resolves.disagreement_iff` shows that the first two verdicts diverge precisely for a [borderline](../PhilLib/Language/Vagueness.lean) profile. This use of the disjunction operation compares two tests without attributing a three-valued logic to Lewis. `Resolves.cemFor_iff` says that restricted conditional excluded middle holds exactly when no admitted test splits the resolutions.

For the set reading, `neg_would_iff` allows moving an external negation into the consequent exactly when there is a selected witness and the answer is uniform. For a whole test family `neg_would_for_iff` requires a witness only if some test is present. With every predicate available, `single_iff_neg_would` recovers **exactly one** selected world. Conditional excluded middle alone permits an empty selection.

## Limits of the comparison

- A nonempty family prevents simultaneous positive and negative support. On an empty family both hold vacuously. This mathematical boundary does not implement an absurd world. A possible antecedent can also have [no closest world](../PhilLib/Logic/Limit.lean). In that case use the sphere analysis separately.
- [Stalnaker (1968), pp. 103–105](Bibliography.md#stalnaker-1968) constrains selection across antecedents. These local choices do not enforce his full conditions. [Nested tests](LogicCompletion.md#can-a-nested-conditional-expose-a-tie-without-a-new-letter) use one fixed CK model. Coordinating arbitrary resolutions across a whole nested formula remains open.
- [Van Fraassen (1966), Definition 10](Bibliography.md#fraassen-1966) considers classical valuations in a model with possible reference failure. [Fine (1975), p. 265](Bibliography.md#fine-1975) discusses sharpening vague language. We reuse the universal support calculation. The reason for varying the index here is a tie between eligible worlds.
