import PhilLib
import Mathlib

/-! A fully qualified PhilLib comparison and Mathlib set notation in one environment. -/

example {M : Type*} {P Q : M → Prop} (h : PhilLib.Comparison.Strict P Q) :
    {m | P m} ⊂ {m | Q m} ∧ Set.Nonempty {m | P m} :=
  ⟨Set.ssubset_iff_exists.mpr ⟨fun {_} => h.forward _, h.converseFails⟩, h.witness⟩
