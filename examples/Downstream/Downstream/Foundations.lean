import PhilLib.Foundations

/-! A restriction of the models preserves implication. Strictness needs two witnesses. -/

namespace Downstream.Foundations
open PhilLib.Comparison

def strong (b : Bool) := b = true
def weak (_ : Bool) := True

theorem original : Strict strong weak where
  forward := fun _ _ => trivial
  converseFails := ⟨false, trivial, Bool.false_ne_true⟩
  witness := ⟨true, rfl⟩

/-- A presentation of the Boolean cases retains strictness exactly when it shows both. -/
theorem retain {A : Type} (view : A → Bool) :
    Strict (strong ∘ view) (weak ∘ view) ↔
      (∃ a, view a = true) ∧ (∃ a, view a ≠ true) := by
  rw [strict_iff_hits original.forward]
  exact and_congr_right fun _ =>
    ⟨fun ⟨a, _, h⟩ => ⟨a, h⟩, fun ⟨a, h⟩ => ⟨a, trivial, h⟩⟩

-- The stronger position still has a witness, but the converse has lost its countermodel.
example : ¬ Strict (strong ∘ fun _ : Unit => true) (weak ∘ fun _ : Unit => true) := by
  intro h
  obtain ⟨_, a, missing⟩ := (retain _).mp h
  exact missing rfl

-- The countermodel alone also fails to establish strictness.
example : ¬ Strict (strong ∘ fun _ : Unit => false) (weak ∘ fun _ : Unit => false) := by
  intro h
  obtain ⟨⟨_, missing⟩, _⟩ := (retain _).mp h
  exact Bool.false_ne_true missing

example (view : Empty → Bool) :
    Implies (strong ∘ view) (weak ∘ view) ∧ ¬ Strict (strong ∘ view) (weak ∘ view) := by
  refine ⟨original.forward.pullback view, fun h => ?_⟩
  obtain ⟨a, _⟩ := h.witness
  exact a.elim

-- A fixed interpreter must work for every utterance. A varying interpreter
-- may depend on the utterance. Restrict the class of interpretation tables.
theorem interpreter_gap {U I A : Type} (table : A → U → I → Prop) :
    Strict (fun a => ∃ i, ∀ u, table a u i) (fun a => ∀ u, ∃ i, table a u i) ↔
      (∃ a i, ∀ u, table a u i) ∧
      ∃ a, (∀ u, ∃ i, table a u i) ∧ ¬ ∃ i, ∀ u, table a u i :=
  strict_iff_hits uniform_implies_pointwise table

-- Distinct interpreters do not help when there is just one utterance.
example : ¬ Strict (fun t : Unit → Bool → Prop => ∃ i, ∀ u, t u i)
    (fun t => ∀ u, ∃ i, t u i) := by
  intro h
  obtain ⟨⟨⟩, ⟨⟩, ne⟩ := (uniform_strict_iff.mp h).1
  exact ne rfl

end Downstream.Foundations
