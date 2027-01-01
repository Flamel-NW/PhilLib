import PhilLibMathlib.Parthood

/-! A common carrier can support distinct mereological interpretations. -/

namespace PhilLibMathlibTest

open PhilLib.Mereology PhilLibMathlib

-- Compare opposite readings on the same objects. Neither instance changes the ambient order.
example {A : Type} [PartialOrder A] {x y : A} (lt : x < y)
    (rev : Parthood (fun a b : A => b ≤ a)) :
    (⟨x⟩ : Part _ (parthoodOfOrder A)) ≤ ⟨y⟩ ∧
    ¬ (⟨x⟩ : Part _ rev) ≤ ⟨y⟩ ∧ x ≤ y := by
  have xy : x ≤ y := le_of_lt lt
  have nyx : ¬ y ≤ x := not_le_of_gt lt
  exact ⟨xy, nyx, xy⟩

-- The strong supplementation hypothesis is still needed for the library's uniqueness proof.
example {A : Type} {P : PhilLib.Relation A} (h : Parthood P) (s : StrongSupplementation P)
    {F : A → Prop} {x y : Part P h}
    (hx : Fusion (fun a b : Part P h => a ≤ b) (fun a => F a.val) x)
    (hy : Fusion (fun a b : Part P h => a ≤ b) (fun a => F a.val) y) : x = y :=
  congrArg Part.mk (fusion_unique P h s ((Part.fusion_iff F x).mpr hx) ((Part.fusion_iff F y).mpr hy))

-- The order representation of PhilLib's two-element chain still fails supplementation.
example : ∃ (P : PhilLib.Relation Bool) (h : Parthood P),
    ¬ StrongSupplementation (fun x y : Part P h => x ≤ y) := by
  obtain ⟨P, h, fail⟩ := order_alone_insufficient
  refine ⟨P, h, fun s => fail ?_⟩
  intro x y p n
  obtain ⟨z, q, disjoint⟩ := weak_of_strong _ (parthoodOfOrder (Part P h)) s
    ⟨x⟩ ⟨y⟩ p (fun e => n (congrArg Part.val e))
  exact ⟨z.val, q, fun o => disjoint ((Part.overlap_iff z ⟨x⟩).mp o)⟩

-- Even a partial order on a singleton has no fusion of the empty family.
example {A : Type} [PartialOrder A] (x : A) :
    ¬ Fusion (fun a b : A => a ≤ b) (fun _ => False) x := by
  intro f
  obtain ⟨_,impossible,_⟩ := (f x).mp ⟨x,le_rfl,le_rfl⟩
  exact impossible

end PhilLibMathlibTest
