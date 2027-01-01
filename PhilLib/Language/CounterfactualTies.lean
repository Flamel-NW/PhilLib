import PhilLib.Logic.SelectionMaps
import PhilLib.Logic.SuccessorTests
import PhilLib.Language.Vagueness

/-!
# Resolving ties at one antecedent

At a fixed input each index picks one world. Both conditionals in a
disjunction use the same index. This does not choose a coherent selector
across antecedents or resolve choices inside a nested conditional.
-/

namespace PhilLib.Counterfactual

open Comparison Vagueness

universe u v z
variable {W : Type u} {R : Type v} {s : Selection W} {w : W} {p : Intension W}

/-- The resolutions pick only selected worlds and reach every selected world.
Different indices may pick the same world. -/
def Resolves (s : Selection W) (w : W) (p : Intension W) (f : R → W) :=
  ∀ x, s w p x ↔ ∃ r, f r = x

/-- The selected worlds themselves index all local choices, even for an empty row. -/
theorem resolves_subtype (s : Selection W) (w : W) (p : Intension W) :
    Resolves s w p (fun x : {x // s w p x} => x.val) := by
  intro x
  exact ⟨fun h => ⟨⟨x,h⟩,rfl⟩, fun ⟨y,e⟩ => e ▸ y.property⟩

/-- Forward transfer for every consequent detects exactly the legality of each pick. -/
theorem would_to_all_iff (s : Selection W) (w : W) (p : Intension W) (f : R → W) :
    (∀ q, Would s p q w → ∀ r, q (f r)) ↔ ∀ r, s w p (f r) :=
  ⟨fun h => h (s w p) (fun _ => id), fun legal _ h r => h _ (legal r)⟩

/-- Reverse transfer for every consequent detects coverage, even with extra picks. -/
theorem all_to_would_iff (s : Selection W) (w : W) (p : Intension W) (f : R → W) :
    (∀ q : Intension W, (∀ r, q (f r)) → Would s p q w) ↔ ∀ x, s w p x → ∃ r, f r = x := by
  constructor
  · exact fun h => h (fun x => ∃ r, f r = x) (fun r => ⟨r,rfl⟩)
  · intro cover q h x hx
    obtain ⟨r,rfl⟩ := cover x hx
    exact h r

variable {f : R → W}

/-- A single conditional is true on the row exactly when all resolutions affirm it. -/
theorem Resolves.would_iff (h : Resolves s w p f) (q : Intension W) :
    Would s p q w ↔ ∀ r, q (f r) :=
  ⟨(would_to_all_iff s w p f).mpr (fun r => (h _).mpr ⟨r,rfl⟩) q,
   (all_to_would_iff s w p f).mpr (fun x => (h x).mp) q⟩

/-- Equality of verdicts for every predicate recovers the exact image. -/
theorem resolves_iff (s : Selection W) (w : W) (p : Intension W) (f : R → W) :
    Resolves s w p f ↔ ∀ q, Would s p q w ↔ ∀ r, q (f r) := by
  refine ⟨fun h => h.would_iff, fun h x => ?_⟩
  have legal := (would_to_all_iff s w p f).mp (fun q => (h q).mp)
  exact ⟨(all_to_would_iff s w p f).mp (fun q => (h q).mpr) x,
    fun ⟨r,e⟩ => e ▸ legal r⟩

/-- Testing an arbitrary family of picks against a row always detects a
missing or extra world exactly when the tests recover arbitrary rows.
The reverse direction uses a subtype as the index of the competing row. -/
theorem resolves_for_iff {I : Type z} (test : I → Intension W) (w : W) (p : Intension W) :
    (∀ (s : Selection W) (J : Type u) (pick : J → W),
      (∀ i, Would s p (test i) w ↔ ∀ r, test i (pick r)) → Resolves s w p pick) ↔
      SuccessorTests.RecoversRows test := by
  unfold SuccessorTests.RecoversRows
  rw [Predication.profile_determines_iff]
  constructor
  · intro detect a b same
    let t : Selection W := fun _ _ => b
    have h := resolves_subtype t w p
    have eq := detect (fun _ _ => a) _ _ (fun i => (same i).trans (h.would_iff (test i)))
    exact funext fun x => propext ((eq x).trans (h x).symm)
  · intro recover s J pick agree
    let image : Intension W := fun x => ∃ r, pick r = x
    have h : Resolves (fun _ _ => image) w p pick := fun _ => Iff.rfl
    have eq : s w p = image := recover (s w p) image
      (fun i => (agree i).trans (h.would_iff (test i)).symm)
    exact fun x => Iff.of_eq (congrFun eq x)

/-- For one consequent, negating the whole conditional and negating the
consequent agree exactly when the row is inhabited and gives a uniform answer. -/
theorem neg_would_iff (s : Selection W) (w : W) (p q : Intension W) :
    (¬ Would s p q w ↔ Would s p (fun x => ¬ q x) w) ↔
    (Would s p q w ∨ Would s p (fun x => ¬ q x) w) ∧ ∃ x, s w p x := by
  constructor
  · intro h
    refine ⟨(Classical.em _).imp id h.mp, ?_⟩
    apply Classical.byContradiction
    intro empty
    have vac (a : Intension W) : Would s p a w :=
      fun x hx => (empty ⟨x,hx⟩).elim
    exact h.mpr (vac _) (vac _)
  · rintro ⟨uniform,x,hx⟩
    exact ⟨fun no => uniform.resolve_left no, fun neg pos => neg x hx (pos x hx)⟩

/-- For restricted tests an empty vocabulary makes exchange vacuous. -/
theorem neg_would_for_iff {I : Type z} (test : I → Intension W)
    (s : Selection W) (w : W) (p : Intension W) :
    (∀ i, ¬ Would s p (test i) w ↔ Would s p (fun x => ¬ test i x) w) ↔
    CEMFor test s w p ∧ (Nonempty I → ∃ x, s w p x) := by
  simp only [neg_would_iff]
  exact ⟨fun h => ⟨fun i => (h i).1, fun ⟨i⟩ => (h i).2⟩,
    fun h i => ⟨h.1 i,h.2 ⟨i⟩⟩⟩

/-- With all predicates, exchange of negation is equivalent to actual single selection. -/
theorem single_iff_neg_would (w : W) (p : Intension W) :
    Equivalent (Single w p)
      (fun s => ∀ q, ¬ Would s p q w ↔ Would s p (fun x => ¬ q x) w) := by
  intro s
  refine (single_iff w p s).trans (Iff.trans ?_ (neg_would_for_iff id s w p).symm)
  exact ⟨fun h => ⟨h.1,fun _ => h.2⟩, fun h => ⟨h.1,h.2 ⟨p⟩⟩⟩

section Support

variable {J : Type} {pick : J → W}

/-- Positive and negative support of one conditional are given by two
universal verdicts. Both are vacuous on the empty family. -/
theorem Resolves.support_iff (h : Resolves s w p pick) (q : Intension W) :
    ((support (q ∘ pick)).pos ↔ Would s p q w) ∧
    ((support (q ∘ pick)).neg ↔ Would s p (fun x => ¬ q x) w) :=
  ⟨(h.would_iff q).symm, (h.would_iff (fun x => ¬ q x)).symm⟩

/-- A split on this consequent is exactly the gap between supertruth of
the disjunction and truth of one disjunct throughout the selected row. -/
theorem Resolves.disagreement_iff (h : Resolves s w p pick) (q : Intension W) :
    Borderline (q ∘ pick) ↔
      SuperOr (q ∘ pick, fun r => ¬ q (pick r)) ∧
      ¬ (Would s p q w ∨ Would s p (fun x => ¬ q x) w) := by
  rw [Vagueness.disagreement_iff (q ∘ pick)]
  exact and_congr Iff.rfl (not_congr (or_congr (h.support_iff q).1 (h.support_iff q).2))

/-- The available consequents pass restricted CEM exactly when none splits
the resolutions. Semantic complements need not be tests themselves. -/
theorem Resolves.cemFor_iff (h : Resolves s w p pick) {I : Type z} (test : I → Intension W) :
    CEMFor test s w p ↔ ∀ i, ¬ Borderline (test i ∘ pick) := by
  refine ⟨fun all i gap => ((h.disagreement_iff _).mp gap).2 (all i), ?_⟩
  intro no i
  exact Classical.byContradiction fun split =>
    no i ((h.disagreement_iff _).mpr ⟨super_em _,split⟩)

end Support

end PhilLib.Counterfactual
