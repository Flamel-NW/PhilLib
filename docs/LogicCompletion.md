# Implication, defeasible rules and the direction of time

[Regression examples](../PhilLibTest/LogicCompletion.lean) · [Earlier logic guide](LogicP2.md) · [Comparisons](Comparisons.md) · [Evidence](Audit.md)

## Does sharing an atom make an implication relevant?

[Relevance](../PhilLib/Logic/Relevance.lean) uses the simplified semantics of basic relevant logic B in [Berto and Jago, *Impossible Worlds*, chapter 6, pp. 127–129](https://tile.loc.gov/storage-services/master/gdc/gdcebookspublic/20/20/71/54/40/2020715440/2020715440.pdf). See also [Relevance Logic, introduction and §§1–2](https://plato.stanford.edu/entries/logic-relevance/). The frame has a designated normal point n. At any site w, a conditional A → B tests all pairs x,y linked from w. Truth of A at x must imply truth of B at y. The link from n consists of exactly the diagonal pairs. Negation at w tests lack of truth at w's twin. Taking the twin twice returns w.

Consequently a conditional holds at n precisely when its antecedent truth region is included in its consequent truth region across **all** sites. This gives detachment at n. No assumption makes every site normal or forces n to be its own twin. A fixed-star singleton gives the classical truth tables.

The proof of variable sharing works for arbitrary nesting in the constant-free language. Add two non-normal sites L and R which are twins. L links only R to L. R links only L to R. Assign each letter on the left of a proposed implication truth at L and falsity at R. Assign letters on the right the opposite pattern. This is possible if the vocabularies are disjoint. The lemma `twin_pattern` proves by induction that each compound retains its side's pattern. The normal point tests the pair (L,L), so the proposed implication fails.

| Formula | Verdict and reason |
| --- | --- |
| p → p | Valid at every normal point by inclusion |
| p → ¬p | Shares a letter but fails on the singleton with p true |
| p → (q → q), with p and q distinct | Classically valid. Variable sharing rules it out in B. |
| (p ∧ ¬p) → q, with p and q distinct | Invalid in B, also witnessed by four-valued support |

## Can a consequence relation tolerate contradictions and still support cut?

[Paraconsistency](../PhilLib/Logic/Paraconsistency.lean) reuses [the four support regimes](../PhilLib/Logic/ManyValued.lean). A positive support bit affirms a sentence and a negative support bit affirms its negation. The valuation may have both bits, a glut, or neither, a gap, when the chosen regime permits it. See [Paraconsistent Logic, §§1 and 3.6–3.7](https://plato.stanford.edu/entries/logic-paraconsistent/).

| Regime | Explosive | Material detachment and disjunctive syllogism | Cut, premise inclusion and substitution |
| --- | --- | --- | --- |
| Classical | yes | yes | yes |
| Strong Kleene K3 | yes | yes | yes |
| LP | no | no | yes |
| FDE | no | no | yes |

The table uses the material abbreviation ¬A ∨ B. A glut on A can support both A and the abbreviation despite lack of support for B. In any single valuation, ruling out a glut just on A recovers detachment. Basic relevant implication has a different clause and does support detachment at a normal point.

A second result relates the two frameworks directly. To read an implication-free formula at w, assign each letter the pair consisting of its truth at w and its lack of truth at the twin. The induction `signed_truth` recovers both signs at once. Conversely, assign truth at two twin sites independently to realize any given support pair. This proves `first_degree` for the exact fragment in the example.

```lean
import PhilLib.Logic.Paraconsistency

open PhilLib Relevance

example {A : Type} (p q : ManyValued.Formula A) :
    Theorem (.imp (embed p) (embed q)) ↔ ManyValued.Consequence .fde ⟨[p], q⟩ :=
  first_degree (p, q)
```

## Which rules survive changes to a conditional?

[ConditionalCalculus](../PhilLib/Logic/ConditionalCalculus.lean) interprets nested conditionals by [selection functions](../PhilLib/Logic/Counterfactual.lean). The selection receives the truth set of the antecedent. The consequent is tested at every selected world. An empty selection therefore makes the conditional true. The syntax distinguishes the material arrow from the conditional. See [Herzig (1996), §§3.1–3.2.1](https://pure.mpg.de/rest/items/item_1825041_4/component/file_2578236/content?download=true).

* **RCEA** replaces provably equivalent antecedents. Their truth sets agree at every world, so they induce the same selection.
* **RCK** transports a deduction from a finite list of premises into conditionals with one common antecedent. The encoding uses a chain of material implications. An empty list allows any antecedent before a theorem. One premise gives monotonicity in the consequent. Two give distribution.
* **ID** asserts A > A. Its exact condition is success of selection. Every selected world must satisfy A.
* **MP** asserts (A > B) → (A → B). Its exact condition is weak centering. If A holds at the evaluation world, that world must be selected.

On one world, selecting nothing validates ID but can falsify MP. Always selecting everything validates MP but can falsify ID. Selecting exactly the antecedent extension gives both, while selecting its complement can violate both. The theorem sets of the two extensions are also independent. Soundness supplies the nonderivability arguments. Completeness is open in this implementation.

## Which tests expose a tie between closest worlds?

Suppose a device changes state. It can change silently or sound an alarm. Both changes are equally close to the unchanged state. Keep the ranking, evaluation world and antecedent fixed. In the [independent client](../examples/Downstream/Downstream/Ties.lean), the antecedent is that a change occurred.

| World | Rank | Change detected | Alarm sounded |
| --- | ---: | --- | --- |
| Unchanged | 0 | No | No |
| Silent change | 1 | Yes | No |
| Audible change | 1 | Yes | Yes |

Restricted conditional excluded middle (`CEMFor`) asks whether each available test has a uniform answer throughout the selection. The change test passes. Adding the alarm test defeats agreement without altering the two selected worlds. Conversely, a report calculated entirely from the old answers and the rank cannot reveal a new disagreement among closest worlds.

Three [local deductions](../PhilLib/Logic/SelectionMaps.lean) distinguish the relevant scopes.

* **One input.** If the tests distinguish any two distinct selected worlds, `single_iff_cemFor` equates single selection with agreement and existence. An empty selection passes all tests and contains at most one world. Without a witness it cannot contain exactly one.
* **Every antecedent within a region.** Fix a natural-number ranking and evaluation world. By `closest_refinement_iff`, agreement on the old tests transfers to the new ones exactly when the new tests respect every tie within the region that the old tests fail to distinguish. To see necessity, take the tied pair itself as the antecedent. This can expose a tie above the regional minimum. The argument requires access to such antecedents. A language restricted to the full region can miss the tie.
* **Every satisfiable antecedent within that region.** By `closest_single_iff`, restricted agreement then guarantees uniqueness exactly when the tests separate distinct worlds of equal rank there. The alarm test alone suffices in the table, although it conflates the first two worlds. Different ranks prevent their joint selection. Satisfiability supplies a witness through `closest_nonempty`.

These are semantic tests over world predicates. A particular object language may express fewer predicates. See the [selection and limit discussion](Models.md#2-stalnaker-lewis-and-conditional-excluded-middle) and [regression examples](../PhilLibTest/CoreRelations.lean) for the scope of the ranking assumption.

## Can a nested conditional expose a tie without a new letter?

Yes. In [ConditionalExpressibility](../PhilLib/Logic/ConditionalExpressibility.lean), fix the selector and the interpretation of each letter. The propositional fragment of CK allows atoms, falsity and material implication. By induction, two worlds that agree on each atom agree on every formula of that fragment. Since every atom is itself a formula, `cemFor_propositional_iff` lets us check restricted conditional excluded middle for the whole fragment by testing the atoms alone. This works even with an empty alphabet or selection. The syntactic restriction matters. The earlier `CK.propEval` treats a conditional as a unit when evaluating a propositional skeleton, so it can still receive a formula containing a conditional.

Now allow a conditional in the consequent. The following model is a PhilLib example using the [CK selection semantics](Bibliography.md#olivetti-2004) of §2, pp. 4–5. Each row gives ranks from one world. Lower ranks are closer, and the diagonal zero is always the unique minimum.

| From | To t | To x | To y | To u | p | q |
| --- | ---: | ---: | ---: | ---: | --- | --- |
| t | 0 | 1 | 1 | 2 | False | True |
| x | 1 | 0 | 2 | 2 | True | False |
| y | 2 | 2 | 0 | 1 | True | False |
| u | 2 | 2 | 1 | 0 | False | False |

At t the closest p-worlds are x and y. Both satisfy p and falsify q, so they agree on every conditional-free formula A. For each such A, conditional excluded middle `(p > A) ∨ (p > ¬A)` holds at t, where `>` is the would conditional. For example, `p > q` is false at t and `p > ¬q` is true.

Now take **B = (¬p > q)**. From x the closest ¬p-world is t, where q holds. From y it is u, where q fails. Thus x satisfies B and y falsifies it. At t **both p > B and p > ¬B fail**. All three selections have witnesses.

At x the only closest p-world is x itself. There, `(p > A) ∨ (p > ¬A)` holds for every CK formula A, including formulas with conditionals. Varying only the evaluation point gives the strict comparison in `FourWorlds.nested_strict`.

The [regression examples](../PhilLibTest/Logic/ConditionalExpressibility.lean) isolate the assumptions. Making q true at x lets a single letter expose the tie. Restoring q and swapping the ranks of t and u in the y row makes **every** CK formula agree at x and y. By `agree_of_center`, strict centering, atomic agreement and equal ranks for each outside world suffice. An antecedent true at both points selects each center in turn. An antecedent false at both leaves the same closest alternatives. Weak centering alone permits x to tie with t at its own center. In that case even a tautological antecedent can give different verdicts on p at x and y.

These are local semantic results. The comparison keeps all closest worlds at every evaluation step. It leaves open how to coordinate choices across a nested formula under single-world resolutions, as well as questions about derivability in CK.

## When can additional information defeat an inference?

[Defeasible](../PhilLib/Logic/Defeasible.lean) fixes the evaluation world. Write s(A) for the chosen set and read A ∼ C as inclusion of s(A) in C. This view lets us compare rules on the same operator as [one-step belief revision](BeliefChange.md). See [Kraus, Lehmann and Magidor, rules (4)–(5) and Definitions 7 and 16](https://arxiv.org/pdf/cs/0202021) and [Lehmann and Magidor, rule (12), Definition 14 and Lemma 15](https://arxiv.org/pdf/cs/0202022).

| Rule preserving C when B is added to A | Condition on the addition |
| --- | --- |
| Monotonicity | No restriction |
| Rational monotonicity | At least one chosen A-world satisfies B |
| Cautious monotonicity | Every chosen A-world satisfies B |

The implications down this table are strict on the same three-world carrier when selections respect inputs and choose from every nonempty input. Rankings can promote a new outcome when the old optimum becomes impossible. To separate the last two rows, let x beat y and leave z incomparable with either. From all three options choose x and z. Removing x retains z but promotes y, defeating rational monotonicity. This order is smooth, so cautious monotonicity still holds. Adding an accepted intermediate proposition leaves choice unchanged exactly when both Cut and cautious monotonicity hold. That converse uses the availability of arbitrary chosen sets as propositions.

## How do the directions of tense interact?

[Tense](../PhilLib/Logic/Tense.lean) interprets Prior's P, H, F and G with one relation and its converse. The Hilbert calculus Kt has a distribution axiom and necessitation for each direction, together with p → GPp and p → HFp. Testing the interaction principles over all predicates forces independently specified directions to be converses. A point without successors refutes Gp → Fp. See [Temporal Logic, §§3.1–3.6](https://plato.stanford.edu/entries/logic-temporal/).

| Schema | Condition on the relation |
| --- | --- |
| FFp → Fp | Transitivity |
| Fp → FFp | Density |
| PFp → (Pp ∨ p ∨ Fp) | Future alternatives sharing a predecessor are comparable |
| FPp → (Pp ∨ p ∨ Fp) | Past alternatives sharing a successor are comparable |

The two linearity requirements vary independently even among irreflexive transitive flows. The past condition holds in the earlier [history cones](Time.md). Neither local condition compares disconnected dates. [TemporalApplications](../PhilLib/Logic/TemporalApplications.lean) proves that global comparability is exactly what lets the three tenses cover every occurrence. Without it a single individual at a disconnected date can evade both scope tests in [the inventory models](MetaphysicsCompletion.md).

## Does the last instant matter?

[LinearTime](../PhilLib/Logic/LinearTime.lean) uses a nonempty initial segment of the natural numbers, finite or infinite. The semantics follows [De Giacomo and Vardi (2013), §2](https://www.cs.rice.edu/~vardi/papers/ijcai13.pdf) for finite traces and [Temporal Logic, §4.3](https://plato.stanford.edu/entries/logic-temporal/) for infinite traces. Atomic data beyond the horizon cannot affect a live instant. At a last instant, strong next fails and weak next holds. The strong until formula p U q requires a witness for q, possibly now, and p at every earlier position from now on. At the final instant it reduces to q. Induction on witness distance proves that strong until gives the least solution of its unfolding rule.

With strict time, Prior's Fp excludes the present. On a discrete trace it agrees with strong next followed by inclusive eventuality. At a live instant, inclusive eventuality is the disjunction of p now and Prior's Fp.

| Formula at the beginning | Finite trace | Infinite trace |
| --- | --- | --- |
| GFp | p at the last position | Every suffix contains some p |
| FGp | p at the last position | Some suffix has only p |

Alternating truth witnesses GFp without FGp on an infinite run. For a [classical truth revision](LanguageCompletion.md), settling on falsity also counts as stability. A run is unstable exactly when both truth and falsity recur arbitrarily late. The liar has this behavior for every initial hypothesis. A truth teller can settle differently on different starts.

```lean
import PhilLib.Logic.TemporalApplications

open PhilLib LTL Language.RevisionTruth

example (h : Name → Prop) :
    Recurs infinite (stream exampleScheme h .liar) ∧
    Recurs infinite (fun n => ¬ stream exampleScheme h .liar n) :=
  liar_recurs exampleScheme (i := .liar) rfl h
```
