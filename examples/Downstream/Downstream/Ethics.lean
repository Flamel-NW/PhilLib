import PhilLib.Ethics

/-! Hold the actual decision fixed while varying the controller's unused branch. -/

namespace Downstream.Ethics
open PhilLib.Agency

def released : Situation := { standby with override := fun _ => none }

example : released = Situation.mk standby.decision (fun _ => none) := rfl

-- Actual nonintervention remains, while an alternative final action becomes available.
example : Unblocked standby ∧ ¬ Alternative standby ∧ Unblocked released ∧ Alternative released :=
  ⟨frankfurt.1, frankfurt.2, rfl, false, by decide⟩

end Downstream.Ethics
