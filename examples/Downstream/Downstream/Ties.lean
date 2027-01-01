import PhilLib.Logic.SelectionMaps

/-! Which facts can an observer use to detect a tie? -/

namespace Downstream.Ties
open PhilLib PhilLib.Counterfactual PhilLib.Counterfactual.ThreeWorlds

private def alarm (x : Option Bool) := x = some true

-- One observer learns only that a change occurred. A second can also
-- ask whether the alarm sounded. The ranking and antecedent stay fixed.
example :
    let s := closest distance
    let richer : Bool → Intension (Option Bool) := fun i => if i then alarm else changed
    CEMFor (fun _ : Unit => changed) s none changed ∧
    ¬ Single none changed s ∧ ¬ CEMFor richer s none changed := by
  intro s richer
  refine ⟨fun _ => .inl fun _ hx => hx.1, fun h => not_cem ((single_iff _ _ _).mp h).1, ?_⟩
  intro agree
  have e := (cemFor_iff richer s none changed).mp agree _ _ (selected true) (selected false) true
  exact Bool.false_ne_true (Option.some.inj (e.mp rfl))

-- The alarm alone confuses silence after a change with no change.
-- These worlds have different ranks, so they can never be selected together.
example :
    (alarm none ↔ alarm (some false)) ∧
    ∀ p, (∃ x, p x) → CEMFor (fun _ : Unit => alarm) (closest distance) none p →
      Single none p (closest distance) := by
  have separate : ∀ x y, distance none x = distance none y → (alarm x ↔ alarm y) → x = y := by
    rintro (_ | (_ | _)) (_ | (_ | _)) <;> simp [distance, alarm]
  refine ⟨by simp [alarm], fun p hp h => ?_⟩
  apply (closest_single_iff (fun _ : Unit => alarm) distance none (fun _ => True)).mpr
    _ p (fun _ _ => trivial) hp h
  exact fun x y _ _ tie same => separate x y tie (same ())

-- Computing a report from the old readings and the rank cannot expose
-- a new disagreement among the closest alternatives.
example {W I J : Type} (test : I → Intension W)
    (report : J → Nat → (I → Prop) → Prop) (rank : W → W → Nat) (w : W) (p : Intension W)
    (h : CEMFor test (closest rank) w p) :
    CEMFor (fun j x => report j (rank w x) (fun i => test i x)) (closest rank) w p := by
  apply (closest_refinement_iff test _ rank w (fun _ => True)).mpr _ p (fun _ _ => trivial) h
  intro x y _ _ tie same j
  have profiles : (fun i => test i x) = (fun i => test i y) := funext fun i => propext (same i)
  rw [tie, profiles]

-- Even all tests together cannot create a witness to an impossible change.
example :
    let s := closest distance
    let impossible : Intension (Option Bool) := fun _ => False
    CEMFor id s none impossible ∧ ¬ Single none impossible s := by
  intro s impossible
  have agreement : CEMFor id s none impossible := fun _ => .inl fun _ hx => hx.1.elim
  refine ⟨agreement, fun unique => ?_⟩
  obtain ⟨_, _, hx⟩ := (single_iff_cemFor id s none impossible
    (fun _ _ hx => hx.1.elim)).mp unique
  exact hx.1

end Downstream.Ties
