import PhilLibMathlib.Models
import PhilLib.Science.Confirmation

/-! Clients of the truth-set adapter, including a vacuous antecedent. -/

namespace PhilLibMathlibTest

open PhilLib PhilLibMathlib

-- The existing finite confirmation model supplies both witnesses.
example : models Confirmation.Predicts ⊂ models Confirmation.Raises ∧
    (models Confirmation.Predicts).Nonempty :=
  strict_iff_ssubset.mp Confirmation.prediction_strict

-- The separating table raises the probability without predicting the evidence.
example : (models Confirmation.Raises \ models Confirmation.Predicts).Nonempty :=
  separates_iff_nonempty.mp Confirmation.prediction_strict.converseFails

example : models Confirmation.Raises = models Confirmation.Favors :=
  equivalent_iff_eq.mp Confirmation.bayes_likelihood

-- An unsatisfiable antecedent is a proper subset here. It cannot be a strict reading.
example : models (fun _ : Unit => False) ⊂ models (fun _ => True) ∧
    ¬ Comparison.Strict (fun _ : Unit => False) (fun _ => True) := by
  refine ⟨Set.ssubset_iff_exists.mpr ⟨fun _ h => h.elim, (), trivial, id⟩, ?_⟩
  intro strict
  obtain ⟨_, impossible⟩ := (strict_iff_ssubset.mp strict).2
  exact impossible

-- Recover strictness from independent set facts on an arbitrary carrier.
example {M : Type*} {P Q : M → Prop} (proper : models P ⊂ models Q)
    {m : M} (hm : P m) : Comparison.Strict P Q :=
  strict_iff_ssubset.mpr ⟨proper, m, hm⟩

universe u v
variable {S : Type u} {M : Type v} {sat : Semantics.Satisfaction S M}
  {Γ Δ : Semantics.Theory S} {p : S}

-- A redundant assumption leaves the admissible models unchanged.
example (h : Semantics.Consequence sat Γ p) :
    models (Semantics.Models sat (Semantics.assume Γ p)) = models (Semantics.Models sat Γ) := by
  rw [models_assume_eq, Set.inter_eq_self_of_subset_left (consequence_iff_subset.mp h)]

-- Compose a theory entailment with a sentence entailment in set notation.
example (strength : ∀ q, Δ q → Semantics.Consequence sat Γ q)
    (h : Semantics.Consequence sat Δ p) : Semantics.Consequence sat Γ p :=
  consequence_iff_subset.mpr
    (Set.Subset.trans (entails_theory_iff_subset.mp strength) (consequence_iff_subset.mp h))

end PhilLibMathlibTest
