import PhilLib.Logic.Counterfactual
import PhilLib.Logic.ModalTranslation
import PhilLib.Logic.Comparison

/-!
# Two uses of restrictions on worlds

An empty selection makes both sides of conditional excluded middle true.
A bounded map may leave whole components of its target unseen.
-/

namespace PhilLib.Counterfactual
open Comparison
universe u
variable {W : Type u}

/-- Exactly one selected world at the given input. -/
def Single (w : W) (p : Intension W) (s : Selection W) :=
  ∃ u, s w p u ∧ ∀ v, s w p v → v = u

/-- Existence is the missing conjunct in the conditional excluded middle test. -/
theorem single_iff (w : W) (p : Intension W) :
    Equivalent (Single w p) (fun s => CEM s w p ∧ ∃ u, s w p u) := by
  intro s
  constructor
  · rintro ⟨u, a, b⟩
    exact ⟨(cem_iff_unique s w p ⟨u, a⟩).mpr ⟨u, a, b⟩, u, a⟩
  · exact fun h => (cem_iff_unique s w p h.2).mp h.1

/-- An empty selection refutes the converse. The positive witness can select the evaluation world independently of the antecedent. -/
theorem single_strict (w : W) (p : Intension W) :
    Strict (Single w p) (fun s => CEM s w p) := by
  refine ((single_iff w p).strict_conj_iff).mpr
    ⟨⟨fun _ _ _ => False, fun _ => .inl (fun _ h => h.elim), fun ⟨_, bad⟩ => bad⟩,
      fun _ _ v => v = w, ?_⟩
  exact (single_iff w p _).mp ⟨w, rfl, fun _ h => h⟩

universe v

/-- Only the worlds selected at this input need to be distinguished.
Restricted agreement alone cannot supply the existence witness. -/
theorem single_iff_cemFor {I : Type v} (test : I → Intension W)
    (s : Selection W) (w : W) (p : Intension W)
    (separate : ∀ x y, s w p x → s w p y → (∀ i, test i x ↔ test i y) → x = y) :
    Single w p s ↔ CEMFor test s w p ∧ ∃ x, s w p x := by
  rw [single_iff w p s]
  refine ⟨fun h => ⟨cemFor_of_cem test h.1, h.2⟩, fun h => ⟨?_, h.2⟩⟩
  exact (cem_iff_atMostOne s w p).mpr fun x y hx hy =>
    separate x y hx hy ((cemFor_iff test s w p).mp h.1 x y hx hy)

universe z

/-- Keep the ranking and evaluation world fixed. Agreement on one vocabulary
passes to another for every antecedent within a region exactly when the latter
cannot split any tied pair there that the former leaves indistinguishable.
Necessity uses two-point antecedents, even for ties above the regional minimum. -/
theorem closest_refinement_iff {I : Type v} {J : Type z}
    (test : I → Intension W) (extra : J → Intension W)
    (rank : W → W → Nat) (w : W) (region : Intension W) :
    (∀ p, Entails p region → CEMFor test (closest rank) w p →
      CEMFor extra (closest rank) w p) ↔
      ∀ x y, region x → region y → rank w x = rank w y →
        (∀ i, test i x ↔ test i y) → ∀ j, extra j x ↔ extra j y := by
  constructor
  · intro transfer x y hx hy tie same
    let pair : Intension W := fun a => a = x ∨ a = y
    have inside : Entails pair region := by
      rintro _ (rfl | rfl) <;> assumption
    have both : ∀ a, pair a → closest rank w pair a := by
      intro a ha
      refine ⟨ha, ?_⟩
      rintro b hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [tie]
    have old : CEMFor test (closest rank) w pair :=
      (cemFor_iff _ _ _ _).mpr fun a b ha hb =>
        (cemFor_iff _ _ _ _).mp ((cemFor_pair_iff test w pair x y).mpr same) a b ha.1 hb.1
    exact (cemFor_iff _ _ _ _).mp (transfer pair inside old) x y
      (both x (.inl rfl)) (both y (.inr rfl))
  · intro refineTests p inside old
    apply (cemFor_iff _ _ _ _).mpr
    intro x y hx hy
    exact refineTests x y (inside x hx.1) (inside y hy.1)
      (Nat.le_antisymm (hx.2 y hy.1) (hy.2 x hx.1))
      ((cemFor_iff _ _ _ _).mp old x y hx hy)

/-- Uniform recovery of a single closest world on satisfiable antecedents
within a region needs separation only within each rank there. The ranking
supplies existence, independently of what the tests express. -/
theorem closest_single_iff {I : Type v} (test : I → Intension W)
    (rank : W → W → Nat) (w : W) (region : Intension W) :
    (∀ p, Entails p region → (∃ x, p x) → CEMFor test (closest rank) w p →
      Single w p (closest rank)) ↔
      ∀ x y, region x → region y → rank w x = rank w y →
        (∀ i, test i x ↔ test i y) → x = y := by
  constructor
  · intro recover x y hx hy tie same
    have full : ∀ p, Entails p region → CEMFor test (closest rank) w p →
        CEM (closest rank) w p := by
      intro p inside old
      by_cases hp : ∃ a, p a
      · exact ((single_iff w p _).mp (recover p inside hp old)).1
      · exact fun _ => .inl fun a ha => False.elim (hp ⟨a, ha.1⟩)
    exact ((closest_refinement_iff test id rank w region).mp full x y hx hy tie same
      (fun a => x = a)).mp rfl
  · intro separate p inside hp old
    apply (single_iff_cemFor test (closest rank) w p ?_).mpr
    · exact ⟨old, closest_nonempty rank w p hp⟩
    · exact fun x y hx hy => separate x y (inside x hx.1) (inside y hy.1)
        (Nat.le_antisymm (hx.2 y hy.1) (hy.2 x hx.1))

/-- On unrestricted selectors at this input, separating tests recover full
conditional excluded middle, without any assumption that a world is selected. -/
theorem cemFor_equivalent {I : Type v} (test : I → Intension W) (w : W) (p : Intension W)
    (separate : Determines (fun x i => test i x) id) :
    Equivalent (fun s => CEM s w p) (fun s => CEMFor test s w p) :=
  fun s => ⟨cemFor_of_cem test, (cemFor_recovery_iff test).mpr separate s w p⟩

/-- If distinct worlds satisfy exactly the same tests, selecting that pair refutes
the converse at any fixed input. The selectors need not respect success. -/
theorem cemFor_strict {I : Type v} (test : I → Intension W) (w : W) (p : Intension W)
    (miss : ¬ Determines (fun x i => test i x) id) :
    Strict (fun s => CEM s w p) (fun s => CEMFor test s w p) := by
  obtain ⟨x,y,agree,diff⟩ := (Determines.not_iff _ _).mp miss
  let pair : Selection W := fun _ _ z => z = x ∨ z = y
  obtain ⟨s,one⟩ := (single_strict w p).witness
  refine ⟨fun _ => cemFor_of_cem test, ⟨pair,?_,?_⟩, s, (single_strict w p).forward s one⟩
  · exact (cemFor_pair_iff test w p x y).mpr (fun i => Iff.of_eq (congrFun agree i))
  · exact fun h => diff ((cem_iff_atMostOne _ _ _).mp h x y (.inl rfl) (.inr rfl))

end PhilLib.Counterfactual

namespace PhilLib.Modal
open Semantics Comparison
variable {A W V : Type}

/-- A fresh propositional letter preserves and reflects all old-language global consequences. -/
theorem fresh_iff (W : Type) (Γ : Theory (Formula A)) :
    Equivalent (Consequence (global W) Γ) (fun p =>
      Consequence (global W) ((fresh A W).image Γ) ((fresh A W).sentence p)) :=
  fresh_conservative W Γ

/-- From an atomic premise, local consequence is strictly stronger on a two-world carrier. -/
theorem local_strict (a : A) :
    Strict (Consequence (localTruth Bool) (fun q => q = .atom a))
      (Consequence (global Bool) (fun q => q = .atom a)) := by
  obtain ⟨m, sat, bad⟩ := local_nec_fails a
  exact ⟨fun _ => local_to_global, ⟨_, global_nec Bool (.atom a), fun h => bad (h m sat)⟩,
    ⟨.atom a, fun _ h => h _ rfl⟩⟩

/-- Truth throughout the source corresponds precisely to truth on the image. -/
theorem image_iff {m : Model A W} {n : Model A V} {f : W → V} (h : BoundedMap m n f) :
    Equivalent (global W m)
      (fun p => ∀ v, (∃ w, f w = v) → localTruth V (n, v) p) := by
  intro p
  constructor
  · rintro a v ⟨w, rfl⟩
    exact (h.local_iff p w).mp (a w)
  · exact fun a w => (h.local_iff p w).mpr (a _ ⟨w, rfl⟩)

/-- A single formula failing outside the image certifies a strict difference. -/
theorem strict_of_missed {m : Model A W} {n : Model A V} {f : W → V}
    (h : BoundedMap m n f) (p : Formula A) (a : global W m p) (b : ¬ global V n p) :
    Strict (global V n) (global W m) :=
  ⟨fun q t w => (h.local_iff q w).mpr (t _), ⟨p, a, b⟩, ⟨.imp .bot .bot, fun _ => id⟩⟩

/-- All target truths transfer, but a missed component can block reflection. -/
theorem missing_strict :
    Strict (global Bool (⟨fun _ _ => False, fun _ v => v = true⟩ : Model Unit Bool))
      (global Unit (⟨fun _ _ => False, fun _ _ => True⟩ : Model Unit Unit)) := by
  have h : BoundedMap (⟨fun _ _ => False, fun _ _ => True⟩ : Model Unit Unit)
      (⟨fun _ _ => False, fun _ v => v = true⟩ : Model Unit Bool) (fun _ => true) :=
    ⟨fun _ _ => ⟨fun _ => rfl, fun _ => trivial⟩, fun _ _ a => a, fun _ _ a => a.elim⟩
  exact strict_of_missed h (.atom ()) (fun _ => trivial) (fun a => Bool.false_ne_true (a false))

end PhilLib.Modal
