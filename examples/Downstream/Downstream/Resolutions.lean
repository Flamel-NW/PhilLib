import PhilLib.Language.CounterfactualTies

/-! A change can be silent or audible. Vary the policy while keeping the ranking fixed. -/

namespace Downstream.Resolutions
open PhilLib PhilLib.Counterfactual PhilLib.Counterfactual.ThreeWorlds PhilLib.Vagueness

private def alarm (x : Option Bool) := x = some true

-- Each Boolean instruction chooses one alternative. Both choices are eligible
-- and no closest alternative is missed.
private theorem complete : Resolves (closest distance) none changed (@some Bool) := by
  rintro (_ | b)
  · exact ⟨fun h => (h.1 rfl).elim, fun ⟨_,e⟩ => by cases e⟩
  · exact ⟨fun _ => ⟨b,rfl⟩, fun _ => selected b⟩

-- At each resolution one conditional wins. Neither wins throughout.
-- Failure of supertruth alone does not give negative support.
example :
    let a := alarm ∘ some
    let s := closest distance
    SuperOr (a, fun b => ¬ a b) ∧
    ¬ (Would s changed alarm none ∨ Would s changed (fun x => ¬ alarm x) none) ∧
    ¬ (support a).pos ∧ ¬ (support a).neg := by
  intro a s
  have gap : Borderline a := ⟨⟨true,rfl⟩,⟨false,by simp [a,alarm]⟩⟩
  obtain ⟨each,split⟩ := (complete.disagreement_iff alarm).mp gap
  obtain ⟨pos,neg⟩ := complete.support_iff alarm
  exact ⟨each,split,fun h => split (.inl (pos.mp h)),fun h => split (.inr (neg.mp h))⟩

-- The coarser question has a common answer. The finer one defeats negation exchange.
example :
    let s := closest distance
    (support (changed ∘ some)).pos ∧
    ¬ (¬ Would s changed alarm none ↔ Would s changed (fun x => ¬ alarm x) none) := by
  intro s
  refine ⟨(complete.support_iff changed).1.mpr (fun _ h => h.1),fun exchange => ?_⟩
  have silent : ¬ Would s changed alarm none :=
    fun h => (by simp [alarm] : ¬ alarm (some false)) (h _ (selected false))
  exact exchange.mp silent _ (selected true) rfl

-- Fixing the audible choice answers the alarm question but misses an eligible world.
example :
    let pick := fun _ : Unit => some true
    (∀ r, alarm (pick r)) ∧ ¬ Resolves (closest distance) none changed pick := by
  intro pick
  refine ⟨fun _ => rfl,fun h => ?_⟩
  have e := (h.would_iff alarm).mpr (fun _ => rfl) _ (selected false)
  simp [alarm] at e

end Downstream.Resolutions
