import PhilLib.Language.PartialDesignation

/-! Translating a report about the delegate picked out in a context. -/

namespace Downstream.Reports

open PhilLib.Language.PartialDesignation

-- Both presentations use the same context and include both circumstances.
-- The second omits the delegate's name at one of them.
private def full (c : Bool) (_ : Bool) := some c
private def partialName (c v : Bool) := if v then some c else none
private def access (_ _ : Bool) := True
private def person (_ : Bool) (d : Bool) := d

-- Every test of the person alone survives in both directions under
-- guarded predication. Requiring a name defeats even the identity test.
example (c : Bool) :
    (∀ p : Bool → Prop, Guarded access (full c) true (fun v d => p (person v d)) ↔
      Guarded access (partialName c) true (fun v d => p (person v d))) ∧
    Required access (full c) true (fun v d => person v d = c) ∧
    ¬ Required access (partialName c) true (fun v d => person v d = c) := by
  have same (i : Bool) : PhilLib.Language.PartialDesignation.Realizes access (full c) true person i ↔
      PhilLib.Language.PartialDesignation.Realizes access (partialName c) true person i := by
    constructor
    · rintro ⟨_, d, _, hd, rfl⟩
      exact ⟨true, d, trivial, hd, rfl⟩
    · rintro ⟨v, d, _, hd, rfl⟩
      cases v
      · cases hd
      · exact ⟨true, d, trivial, hd, rfl⟩
  refine ⟨fun p => ⟨?_, ?_⟩, fun _ _ => ⟨c, rfl, rfl⟩, fun h => ?_⟩
  · exact (guarded_transfer_iff access (full c) true person access (partialName c) true
      person).mpr (fun i => (same i).mpr) p
  · exact (guarded_transfer_iff access (partialName c) true person access (full c) true
      person).mpr (fun i => (same i).mp) p
  · obtain ⟨_, hfalse⟩ := ((required_iff_guarded ..).mp h).2 false trivial
    cases hfalse

-- Retaining the circumstance as well as the person defeats reflection
-- even for guarded reports. The use context is unchanged.
example (c : Bool) :
    Guarded access (partialName c) true (fun v d => (v, d) = (true, c)) ∧
    ¬ Guarded access (full c) true (fun v d => (v, d) = (true, c)) := by
  constructor
  · intro v d x e
    cases v
    · cases e
    · exact congrArg (Prod.mk true) (Option.some.inj e).symm
  · intro h
    exact Bool.false_ne_true (congrArg Prod.fst (h false trivial c rfl))

end Downstream.Reports
