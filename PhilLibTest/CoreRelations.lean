import PhilLib.Language.Boundaries
import PhilLib.Logic.SelectionMaps
import PhilLib.Epistemology.Basing
import PhilLib.Metaphysics.FoundationsAndParts

/-! Regression tests for the seven original entries and their comparison carriers. -/

open PhilLib PhilLib.Comparison

example : ¬ ∃ p : Unit → Prop, ∀ s,
    Language.Venus.recognized s ↔ p (Language.Venus.denote s) :=
  fun h => Language.Venus.recognition_not_extensional
    ((Language.extensional_iff _ _).mpr h)

example : ¬ Compatible (fun p : Nat → Prop => p 0 ∧ ¬ p 3) (Vagueness.Tolerant 3) :=
  fun ⟨p, h, a⟩ => (Vagueness.sorites 3 (by decide)).impossible p h.1 h.2 a

example : Separates (fun p : Bool → Nat → Prop => ∀ w, ∃ i, i < 2 ∧ p w i ∧ ¬ p w (i+1))
    (fun p => ∃ i, i < 2 ∧ ∀ w, p w i ∧ ¬ p w (i+1)) := Vagueness.uniform_strict.converseFails

section Selection
open Counterfactual

-- Success and a true antecedent still leave the witness missing.
example :
    let s : Selection Unit := fun _ _ _ => False
    (∀ w p v, s w p v → p v) ∧ CEM s () (fun _ => True) ∧
      ¬ Single () (fun _ => True) s := by
  intro s
  exact ⟨fun _ _ _ h => h.elim, fun _ => .inl (fun _ h => h.elim), fun ⟨_, a, _⟩ => a⟩

-- Cardinality alone allows the chosen world to falsify a satisfiable antecedent.
example :
    let s : Selection Bool := fun _ _ v => v = false
    let p : Intension Bool := fun v => v = true
    (∃ v, p v) ∧ Single false p s ∧ ¬ Would s p p false := by
  intro s p
  exact ⟨⟨true, rfl⟩, ⟨false, rfl, fun _ h => h⟩, fun h => Bool.false_ne_true (h false rfl)⟩

-- Keep the ranked tie fixed. Deciding a disjunction at each alternative
-- does not give a uniform verdict across both alternatives.
open ThreeWorlds in
example :
    let s := closest distance
    let q : Intension (Option Bool) := fun v => v = some true
    CEMFor (fun _ : Unit => fun _ => True) s none changed ∧
      Would s changed (fun v => q v ∨ ¬ q v) none ∧
      ¬ CEMFor (fun _ : Unit => q) s none changed := by
  intro s q
  refine ⟨fun _ => .inl (fun _ _ => trivial), fun v _ => Classical.em (q v), ?_⟩
  intro middle
  have agree := (cemFor_iff _ _ _ _).mp middle _ _ (selected true) (selected false) ()
  exact Bool.false_ne_true (Option.some.inj (agree.mp rfl))

-- For this input, separation is needed only within the actual selection.
-- No success or separation hypothesis on other inputs enters the proof.
example {W I : Type} (s : Selection W) (w : W) (p : Intension W) (test : I → Intension W)
    (separate : ∀ x y, s w p x → s w p y → (∀ i, test i x ↔ test i y) → x = y)
    (verdict : CEMFor test s w p) (witness : ∃ x, s w p x) : Single w p s :=
  (single_iff_cemFor test s w p separate).mpr ⟨verdict, witness⟩

-- A singleton forces agreement even with no tests at all.
example {W : Type} (s : Selection W) (w : W) (p : Intension W) (h : Single w p s) :
    CEMFor (fun _ : Empty => p) s w p ∧ ∃ x, s w p x := by
  apply (single_iff_cemFor _ _ _ _ ?_).mp h
  exact fun x y hx hy _ => (cem_iff_atMostOne _ _ _).mp ((single_iff w p s).mp h).1 x y hx hy

open ThreeWorlds

-- All worlds together have a unique closest point. Restricting the
-- antecedent to a pair above that minimum exposes the unresolved tie.
example :
    let s := closest distance
    let test : Unit → Intension (Option Bool) := fun _ => changed
    Single none (fun _ => True) s ∧
    ¬ (∀ p, Entails p (fun _ => True) → (∃ x, p x) → CEMFor test s none p →
      Single none p s) := by
  intro s test
  refine ⟨⟨none, ⟨trivial, fun _ _ => Nat.zero_le _⟩, ?_⟩, fun recover => ?_⟩
  · intro v hv
    exact strengthening_fails.1 v hv
  · have e := (closest_single_iff test distance none (fun _ => True)).mp recover
      (some false) (some true) trivial trivial rfl
      (fun _ => iff_of_true (selected false).1 (selected true).1)
    cases e

-- Restricting antecedents to a region missing one end of the tie
-- permits transfer to arbitrary tests, even from the empty vocabulary.
example :
    ∀ p, Entails p (fun x => x ≠ some true) →
      CEMFor (fun _ : Empty => changed) (closest distance) none p →
      CEM (closest distance) none p := by
  apply (closest_refinement_iff (fun _ : Empty => changed) id distance none
    (fun x => x ≠ some true)).mpr
  intro x y hx hy tie _ q
  have e : x = y := by
    rcases x with _ | (_ | _) <;> cases y <;> simp_all [distance]
  rw [e]

-- Test indices need not inhabit the same universe. A predicate of the
-- selected rank cannot break any tie, regardless of the original tests.
example {W I : Type} (test : I → Intension W) (rank : W → W → Nat) (w : W) :
    ∀ p, Entails p (fun _ => True) → CEMFor test (closest rank) w p →
      CEMFor (fun T : ULift.{1} (Nat → Prop) => fun x => T.down (rank w x))
        (closest rank) w p := by
  apply (closest_refinement_iff _ _ _ _ _).mpr
  intro x y _ _ tie _ T
  rw [tie]

end Selection

example : Separates (fun s => Counterfactual.CEM s () (fun _ => True))
    (Counterfactual.Single () (fun _ => True)) := (Counterfactual.single_strict _ _).converseFails

example {A : Type} (a : A) :
    Separates (Semantics.Consequence (Modal.global Bool) (fun q => q = .atom a))
      (Semantics.Consequence (Modal.localTruth Bool) (fun q => q = .atom a)) :=
  (Modal.local_strict a).converseFails

example {A W V : Type} {m : Modal.Model A W} {n : Modal.Model A V} {f : W → V}
    (h : Modal.BoundedMap m n f) (p : Modal.Formula A) (a : Modal.global W m p) (w : W) :
    Modal.localTruth V (n, f w) p := (Modal.image_iff h p).mp a _ ⟨w, rfl⟩

example : ¬ Grounding.Founded Grounding.regress := by
  intro a
  obtain ⟨w, h, _⟩ := a 0
  exact Grounding.regress_no_base w h

example : ∃ f : Bool → Prop, (∀ x y, Mereology.Fusion Eq f x → Mereology.Fusion Eq f y → x = y) ∧
    ¬ ∃ x, Mereology.Fusion Eq f x := Mereology.fusion_strict.converseFails

example {X P M : Type} (s : Evidence.Profile X P M) (h : Evidence.InternalEvidence s)
    (j : X → P → Prop) (e : Evidence.Evidentialist s j) :
    Determines s.mental j := (Evidence.transfer_iff s).mp h _ e

example {X P M : Type} (s : Evidence.Profile X P M) (j held b : X → P → Prop)
    (h : Evidence.Evidentialist s j)
    (a : Evidence.Evidentialist s (fun x p => held x p ∧ b x p)) :
    Evidence.Evidentialist s (Evidence.Based j held b) :=
  (Evidence.based_iff s held b).mpr a j h
