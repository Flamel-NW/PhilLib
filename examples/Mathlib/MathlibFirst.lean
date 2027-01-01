import Mathlib
import PhilLib

/-! Mathlib order inference and PhilLib's supplementation theorem coexist. -/

example {A : Type} [PartialOrder A]
    (s : PhilLib.Mereology.StrongSupplementation (fun x y : A => x ≤ y)) :
    PhilLib.Mereology.WeakSupplementation (fun x y : A => x ≤ y) :=
  PhilLib.Mereology.weak_of_strong _
    ⟨le_refl, fun _ _ _ => le_trans, fun _ _ => le_antisymm⟩ s
