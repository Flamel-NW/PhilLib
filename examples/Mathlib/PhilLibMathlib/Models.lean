import Mathlib.Data.Set.Basic
import PhilLib.Foundations.Semantics

/-!
# Truth sets on a fixed class of models

The carrier and the interpretation stay explicit. Equality of truth sets
expresses extensional agreement on this carrier. It leaves the identity of the
sentences, their meanings and their proof systems open.
-/

namespace PhilLibMathlib

open PhilLib

universe u v
variable {M : Type u} {S : Type v} {P Q : M → Prop}

/-- The admissible models at which a reading holds. -/
def models (P : M → Prop) : Set M := {m | P m}

/-- Membership evaluates the original reading. -/
theorem mem_models {m : M} : m ∈ models P ↔ P m := Iff.rfl

/-- An implication gives an inclusion even for an empty antecedent. -/
theorem implies_iff_subset : Comparison.Implies P Q ↔ models P ⊆ models Q := Iff.rfl

/-- Equivalent readings pick out exactly the same models. -/
theorem equivalent_iff_eq : Comparison.Equivalent P Q ↔ models P = models Q :=
  ⟨fun h => congrArg models h.eq, fun h m => Set.ext_iff.mp h m⟩

/-- The set difference retains the orientation of a counterexample. -/
theorem separates_iff_nonempty :
    Comparison.Separates P Q ↔ (models P \ models Q).Nonempty := Iff.rfl

/-- Strict implication additionally needs a model of the stronger reading.
The proper inclusion supplies only the counterexample to the converse. -/
theorem strict_iff_ssubset :
    Comparison.Strict P Q ↔ models P ⊂ models Q ∧ (models P).Nonempty := by
  rw [Set.ssubset_iff_exists]
  exact ⟨fun h => ⟨⟨implies_iff_subset.mp h.forward, h.converseFails⟩, h.witness⟩,
    fun ⟨⟨inc, sep⟩, witness⟩ => ⟨implies_iff_subset.mpr inc, sep, witness⟩⟩

variable {sat : Semantics.Satisfaction S M} {Γ Δ : Semantics.Theory S} {p : S}

/-- Entailment restricts the truth test to models of the premises. -/
theorem consequence_iff_subset :
    Semantics.Consequence sat Γ p ↔
      models (Semantics.Models sat Γ) ⊆ models (fun m => sat m p) :=
  Semantics.consequence_iff.trans implies_iff_subset

/-- Strengthening the theory shrinks its model class. -/
theorem entails_theory_iff_subset :
    (∀ q, Δ q → Semantics.Consequence sat Γ q) ↔
      models (Semantics.Models sat Γ) ⊆ models (Semantics.Models sat Δ) :=
  Semantics.entails_theory_iff.trans implies_iff_subset

/-- Extend the premises by intersecting the old models with the new truth set. -/
theorem models_assume_eq :
    models (Semantics.Models sat (Semantics.assume Γ p)) =
      models (Semantics.Models sat Γ) ∩ models (fun m => sat m p) :=
  Set.ext fun m => Semantics.models_assume m

end PhilLibMathlib
