import PhilLib

/-! Combine an ethical conflict with the general rule for restricting a model class. -/

namespace Downstream.Root
open PhilLib.Agency PhilLib.Comparison

/-- A restricted family of responsibility rules must realize both positions separately. -/
theorem conflict_on {I : Type} (rules : I → Attribution) :
    Conflict (PAP ∘ rules) (ActualSuffices ∘ rules) ↔
      Hits rules PAP ∧ Hits rules ActualSuffices :=
  conflict_iff_hits pap_conflict.incompatible rules

-- A single policy can leave the pair incompatible while ruling out a full conflict.
example : ¬ Conflict (PAP ∘ fun _ : Unit => Alternative)
    (ActualSuffices ∘ fun _ : Unit => Alternative) := by
  intro h
  obtain ⟨_, _, give⟩ := (conflict_on _).mp h
  exact frankfurt.2 (give standby frankfurt.1)

open PhilLib.Credence

-- One positive price recovers the equation on the opposite answer.
-- This statement makes no claim that an arbitrary price list is rational.
example {W : Type} {b c : Book W} {e : Event W}
    (prices : Mixture b e c) (live : 0 < b.quote e) :
    StableCell b (outside e) c :=
  prices.stableCells.2 live

-- A caller can supply the split for this partition in place of full additivity.
example {W : Type} {b c : Book W} {e : Event W} (h : Rigid b e c)
    (split : ∀ a, c.quote a = c.quote (meet a e) + c.quote (meet a (outside e))) :
    Mixture b e c :=
  h.mixture split

-- The named prior-coherence argument of the original interface is retained.
example {W : Type} {b c : Book W} {e : Event W} (prior : Coherent b)
    (post : Coherent c) (yes : 0 < b.quote e) (no : 0 < b.quote (outside e)) :
    Rigid b e c ↔ Mixture b e c :=
  mixture_iff b e (hb := prior) yes no ⟨c, post⟩

-- In an arbitrary relation, recovering parthood from overlap already
-- forces transitivity. Antisymmetry is a separate identity condition.
example {A : Type} (P : PhilLib.Relation A)
    (recover : ∀ x y, P x y ↔ ∀ z, PhilLib.Mereology.Overlap P z x →
      PhilLib.Mereology.Overlap P z y) : PhilLib.Frame.Transitive P :=
  ((PhilLib.Mereology.overlap_recovery_iff P).mp recover).1

end Downstream.Root
