import PhilLib.Metaphysics.Mereology
import Mathlib.Order.Defs.PartialOrder

/-!
# Representing a chosen parthood relation as a partial order

The carrier here has the universe of PhilLib's mereology. A particular
interpretation supplies the relation. Order laws alone leave supplementation
and the existence of fusions open.
-/

namespace PhilLibMathlib

open PhilLib.Mereology

variable {A : Type}

/-- Read a given order as the three structural laws of parthood. -/
theorem parthoodOfOrder (A : Type) [PartialOrder A] :
    Parthood (fun x y : A => x ≤ y) :=
  ⟨le_refl, fun _ _ _ => le_trans, fun _ _ => le_antisymm⟩

/-- Each interpretation gets its own ordered copy, leaving other orders on A intact. -/
structure Part (P : PhilLib.Relation A) (h : Parthood P) where
  val : A

namespace Part

variable {P : PhilLib.Relation A} {h : Parthood P}

instance : PartialOrder (Part P h) where
  le x y := P x.val y.val
  le_refl x := h.refl x.val
  le_trans x y z := h.trans x.val y.val z.val
  le_antisymm x y hxy hyx := congrArg Part.mk (h.antisymm x.val y.val hxy hyx)

/-- Comparison in the selected order reflects and preserves parthood. -/
theorem le_iff (x y : Part P h) : x ≤ y ↔ P x.val y.val := Iff.rfl

/-- Proper parts use nonidentity, with antisymmetry supplying the converse. -/
theorem lt_iff (x y : Part P h) : x < y ↔ P x.val y.val ∧ x.val ≠ y.val := by
  rw [lt_iff_le_not_ge]
  exact ⟨fun ⟨p,n⟩ => ⟨p, fun e => n (e ▸ h.refl x.val : P y.val x.val)⟩,
    fun ⟨p,n⟩ => ⟨p, fun q => n (h.antisymm _ _ p q)⟩⟩

/-- A common lower bound is an actual common part, including any bottom element. -/
theorem overlap_iff (x y : Part P h) :
    Overlap P x.val y.val ↔ ∃ z : Part P h, z ≤ x ∧ z ≤ y :=
  ⟨fun ⟨z,p,q⟩ => ⟨⟨z⟩,p,q⟩, fun ⟨z,p,q⟩ => ⟨z.val,p,q⟩⟩

/-- Transport the overlap clause of fusion without postulating any supremum. -/
theorem fusion_iff (F : A → Prop) (x : Part P h) :
    Fusion P F x.val ↔ Fusion (fun a b : Part P h => a ≤ b) (fun a => F a.val) x := by
  constructor
  · intro f z
    exact (overlap_iff z x).symm.trans ((f z.val).trans
      ⟨fun ⟨y,p,o⟩ => ⟨⟨y⟩, p, (overlap_iff z ⟨y⟩).mp o⟩,
       fun ⟨y,p,o⟩ => ⟨y.val, p, (overlap_iff z y).mpr o⟩⟩)
  · intro f z
    let w : Part P h := ⟨z⟩
    exact (overlap_iff w x).trans ((f w).trans
      ⟨fun ⟨y,p,o⟩ => ⟨y.val, p, (overlap_iff w y).mpr o⟩,
       fun ⟨y,p,o⟩ => ⟨⟨y⟩, p, (overlap_iff w ⟨y⟩).mp o⟩⟩)

end Part
end PhilLibMathlib
