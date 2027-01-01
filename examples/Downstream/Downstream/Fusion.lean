import PhilLib.Metaphysics.Mereology

/-! Keep the members and available objects fixed while varying parthood. -/

namespace Downstream.Fusion
open PhilLib PhilLib.Mereology

private def chosen (x : Bool) := x = true
private def chain (x y : Bool) := x = false ∨ y = true

-- A common bottom hides the failed inclusion even from all overlap probes.
-- The same singleton has two fusions and one omits its sole member.
example : Parthood chain ∧ ¬ StrongSupplementation chain ∧
    (∀ z, Overlap chain z true → Overlap chain z false) ∧ ¬ chain true false ∧
    Fusion chain chosen false ∧ Fusion chain chosen true := by
  have order : Parthood chain := by
    refine ⟨fun x => by cases x <;> simp [chain], ?_, ?_⟩
    · rintro x y z (hx | hy) h
      · exact Or.inl hx
      · exact Or.inr (h.resolve_left fun e => Bool.false_ne_true (e.symm.trans hy))
    · intro x y
      cases x <;> cases y <;> simp [chain]
  have all (z x : Bool) : Overlap chain z x := ⟨false, Or.inl rfl, Or.inl rfl⟩
  have absent : ¬ chain true false := by simp [chain]
  have fuse (x : Bool) : Fusion chain chosen x :=
    fun z => ⟨fun _ => ⟨true, rfl, all z true⟩, fun _ => all z x⟩
  refine ⟨order, ?_, fun z _ => all z false, absent, fuse false, fuse true⟩
  exact fun s => absent ((strong_iff chain order).mp s true false |>.mpr fun z _ => all z false)

-- With equality on the same objects, the same test recovers the relation.
-- Containment now rules out the false candidate.
example : Parthood (@Eq Bool) ∧ StrongSupplementation (@Eq Bool) ∧
    (∀ x y : Bool, x = y ↔ ∀ z, Overlap Eq z x → Overlap Eq z y) ∧
    Fusion Eq chosen true ∧ ¬ Fusion Eq chosen false := by
  have order : Parthood (@Eq Bool) :=
    ⟨fun _ => rfl, fun _ _ _ a b => a.trans b, fun _ _ a _ => a⟩
  have recover : ∀ x y : Bool, x = y ↔ ∀ z, Overlap Eq z x → Overlap Eq z y := by
    intro x y
    refine ⟨fun e => e ▸ fun _ h => h, fun h => ?_⟩
    obtain ⟨_, a, b⟩ := h x ⟨x, rfl, rfl⟩
    exact a.symm.trans b
  have s := (strong_iff Eq order).mpr recover
  refine ⟨order, s, recover, ?_, fun f => ?_⟩
  · exact (fusion_iff_covered Eq order.refl order.trans (F := chosen)
      (fun _ h => h)).mpr fun z hz => ⟨true, rfl, z, rfl, hz⟩
  · exact Bool.false_ne_true ((Fusion.part_iff Eq f order.trans s false).mp rfl true rfl).symm

-- A client that has computed a least upper bound can use an existence
-- proof to certify that candidate, then use antisymmetry for uniqueness.
example {A : Type} (P : Relation A) (order : Parthood P) (s : StrongSupplementation P)
    {F : A → Prop} {u : A} (upper : ∀ y, F y → P y u)
    (least : ∀ v, (∀ y, F y → P y v) → P u v) :
    (∃ x, Fusion P F x) ↔ Fusion P F u ∧ ∀ x, Fusion P F x → x = u := by
  constructor
  · intro existsFusion
    have covered := (exists_fusion_iff_covered P order.trans s upper least).mp existsFusion
    have f := (fusion_iff_covered P order.refl order.trans upper).mpr covered
    exact ⟨f, fun _ g => fusion_unique P order s g f⟩
  · exact fun h => ⟨u,h.1⟩

end Downstream.Fusion
