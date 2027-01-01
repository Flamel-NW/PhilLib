import PhilLib.Logic.Quantified

/-! Test named arguments and two independent universe levels in both orders. -/

namespace Downstream.Quantified
open PhilLib PhilLib.Quantified

-- Admitting only the actual world makes both schemata hold, even for empty local domains.
example (E : Domain Bool Type) : Barcan Eq E ∧ ConverseBarcan Eq E :=
  (both_iff (W := Bool) (D := Type) Eq E).mpr fun _ _ h => congrArg E h

-- Growing domains invalidate the first schema when the world type is larger.
example (R : Relation Type) (E : Domain Type Bool) (w v : Type)
    (edge : R w v) (added : E v true) (absent : ¬ E w true) :
    ¬ Barcan R E := fun h =>
  absent ((barcan_iff.{1, 0} (D := Bool) R E).mp h w v edge true added)

end Downstream.Quantified
