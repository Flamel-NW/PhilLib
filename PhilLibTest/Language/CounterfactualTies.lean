import PhilLib.Language.CounterfactualTies
import PhilLib.Logic.Limit

/-! Vary the resolution family, the available tests and the existence of minima. -/

namespace PhilLibTest.CounterfactualTies
open PhilLib PhilLib.Counterfactual PhilLib.Vagueness

universe u

private def both : Selection Bool := fun _ _ _ => True
private def first : Selection Bool := fun _ _ x => x = false
private def yes : Intension Bool := fun _ => True

-- A test separating the worlds can miss a deletion. Its complement exposes it.
example :
    let pick := fun _ : Unit => false
    let test := fun b : Bool => b = true
    (∀ q, Would both yes q true → ∀ r, q (pick r)) ∧
    (Would both yes test true ↔ ∀ r, test (pick r)) ∧
    (∀ r, ¬ test (pick r)) ∧ ¬ Would both yes (fun x => ¬ test x) true ∧
    ¬ Resolves both true yes pick := by
  intro pick test
  exact ⟨(would_to_all_iff ..).mpr (fun _ => trivial),
    ⟨fun all _ => all false trivial,fun all => (Bool.false_ne_true (all ())).elim⟩,
    fun _ => Bool.false_ne_true, fun all => all true trivial rfl,
    fun h => ((h true).mp trivial).elim fun _ e => Bool.false_ne_true e⟩

-- All candidates are covered. The extra pick defeats the forward implication.
example :
    (∀ q : Intension Bool, (∀ r, q (id r)) → Would first yes q true) ∧
    Would first yes (fun x => x = false) true ∧ ¬ (∀ r : Bool, id r = false) :=
  ⟨(all_to_would_iff ..).mpr (fun x _ => ⟨x,rfl⟩), fun _ h => h,
    fun h => Bool.false_ne_true (h true).symm⟩

-- Allowing independent picks for the two occurrences defeats the disjunction.
example :
    let a := fun b : Bool => b = true
    Resolves both true yes id ∧ SuperOr (a, fun b => ¬ a b) ∧
      ¬ (∀ r t, a r ∨ ¬ a t) := by
  intro a
  refine ⟨(resolves_iff ..).mpr ?_, super_em a, fun h => ?_⟩
  · exact fun _ => ⟨fun h b => h b trivial, fun h b _ => h b⟩
  · exact (h false true).elim Bool.false_ne_true (fun no => no rfl)

-- Two indices for the same selected world never split on a world predicate.
-- probe: cf_duplicate
example :
    let pick := fun _ : Bool => false
    Resolves first true yes pick ∧
    (∀ q : Intension Bool, ¬ Borderline (q ∘ pick)) ∧
    ∀ q, ¬ Would first yes q true ↔ Would first yes (fun x => ¬ q x) true := by
  intro pick
  have h : Resolves first true yes pick := fun _ =>
    ⟨fun e => ⟨true,e.symm⟩,fun ⟨_,e⟩ => e.symm⟩
  have one : Single true yes first := ⟨false,rfl,fun _ e => e⟩
  exact ⟨h, (h.cemFor_iff id).mp ((single_iff _ _ _).mp one).1,
    (single_iff_neg_would _ _ _).mp one⟩

-- No test means no exchange instance. Adding even a constant test detects
-- the difference between two vacuous conditionals and a genuine choice.
-- probe: cf_vacant
example :
    let s : Selection Bool := fun _ _ _ => False
    let test : Empty → Intension Bool := Empty.elim
    CEM s true yes ∧
    (∀ i, ¬ Would s yes (test i) true ↔ Would s yes (fun x => ¬ test i x) true) ∧
    ¬ (¬ Would s yes yes true ↔ Would s yes (fun x => ¬ yes x) true) := by
  intro s test
  exact ⟨fun _ => .inl fun _ h => h.elim, fun i => i.elim,
    fun h => (h.mpr (fun _ e => e.elim)) (fun _ _ => trivial)⟩

-- A constant vocabulary hides the split, but allowing all consequents exposes it.
-- probe: cf_split
example :
    (¬ Would both yes yes true ↔ Would both yes (fun x => ¬ yes x) true) ∧
    ¬ (∀ q, ¬ Would both yes q true ↔ Would both yes (fun x => ¬ q x) true) := by
  refine ⟨(neg_would_iff ..).mpr ⟨.inl (fun _ _ => trivial),true,trivial⟩, fun h => ?_⟩
  have one := (single_iff_neg_would _ _ _).mpr h
  exact Bool.false_ne_true ((cem_iff_atMostOne ..).mp ((single_iff _ _ _).mp one).1
    false true trivial trivial)

-- Even with a possible antecedent, a nonattained minimum leaves both
-- support bits vacuous. The sphere test can reject both disjuncts.
open Closeness in
example :
    let f := fun x : {x // Nearest approach change x} => x.val
    (∃ x, change x) ∧ ∃ q, (support (q ∘ f)).pos ∧ (support (q ∘ f)).neg ∧
      ¬ (Sphere approach change q ∨ Sphere approach change (fun x => ¬ q x)) := by
  intro f
  obtain ⟨q,⟨pos,neg⟩,neither⟩ := alternating
  exact ⟨⟨some 0,by simp [change]⟩,q,fun x => pos _ x.property,
    fun x => neg _ x.property,neither⟩

-- All point-deleting tests detect an incorrect image, in any world universe.
example {W : Type u} (w : W) (p : Intension W) (s : Selection W) {J : Type u}
    (pick : J → W)
    (reports : ∀ x, Would s p (fun y => y ≠ x) w ↔ ∀ r, pick r ≠ x) :
    Resolves s w p pick := by
  let test := fun x y : W => y ≠ x
  have recover : SuccessorTests.RecoversRows test :=
    (SuccessorTests.recover_iff_omits test).mpr fun x _ =>
      ⟨x,fun ne => ne rfl,fun y _ h => Classical.byContradiction h⟩
  exact (resolves_for_iff test w p).mpr recover s J pick reports

end PhilLibTest.CounterfactualTies
