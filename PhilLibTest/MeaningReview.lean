import PhilLib.Logic.Limit
import PhilLib.Logic.MixedStandards
import PhilLib.Language.PartialDesignation
import PhilLib.Language.MaterialInference
import PhilLib.Language.Uptake

/-! Regression tests for alternative readings of the logic and language results. -/

namespace PhilLibTest.MeaningReview

open PhilLib PhilLib.Comparison

section Thresholds

open Closeness

example : ¬ Equivalent (Sphere approach change) (Minima approach change) := by
  intro h
  obtain ⟨w,e⟩ := (limit_iff _ _).mpr h ⟨some 4,by simp [change]⟩
  exact no_minimum w e

example : Sphere approach change (fun w => 7 ≤ w.getD 0) :=
  (eventual _).mpr ⟨7,fun _ h => h⟩

example : ¬ Sphere approach change (fun w => w = some 7) := by
  intro h
  obtain ⟨m,k⟩ := (eventual _).mp h
  have e := Option.some.inj (k (m+8) (by omega))
  omega

example : Equivalent (Sphere approach (fun _ => False)) (Minima approach (fun _ => False)) :=
  (limit_iff _ _).mp (fun h => h.elim fun _ e => e.elim)

end Thresholds

section Standards

open MixedStandards ManyValued

example (p : Formula Bool) :
    Mixed strictTruth tolerant ⟨[p],p⟩ ∧ ¬ Mixed tolerant strictTruth ⟨[p],p⟩ :=
  ⟨(st_iff _).mpr (identity _ _),(ts_empty _).mp⟩

example : ¬ Implies (Mixed (A := Bool) strictTruth tolerant) (Mixed tolerant tolerant) := by
  obtain ⟨s,h,k⟩ := lp_strict_classical.converseFails
  exact fun f => k ((tolerant_iff _).mp (f s ((st_iff _).mpr h)))

example : Paraconsistent .lp ∧ SupportsMP arrow .lp ∧ ¬ Detaches .lp := by
  have k : Paraconsistent .lp := (paraconsistent_iff _).mpr (.inl rfl)
  exact ⟨k,detaches _,fun h => k ((detaches_iff _).mp h)⟩

example (p : Formula Bool) :
    ∀ v, (∀ i, Allows .fde (v i)) → (arrow (eval v p) (eval v p)).pos :=
  (deduction .fde p p).mp (identity _ _)

end Standards

section Bearers

open Language.PartialDesignation

-- The local term fails at false. Both guarded scopes ignore this point.
private def bearer (w : Bool) : Option Bool := if w then some true else none

example : Equivalent (Guarded (fun _ _ => True) bearer true)
    (Fixed (fun _ _ => True) bearer true true) := by
  refine (guarded_iff (fun _ _ => True) bearer).mp ?_ true true rfl
  intro w v _ x y a b
  cases w <;> cases v <;> simp_all [bearer]

example : ¬ Required (fun _ _ => True) bearer true (fun _ _ => True) := by
  intro h
  obtain ⟨_,e,_⟩ := h false trivial
  cases e

example : ¬ Available (fun _ _ => True) bearer := by
  intro h
  obtain ⟨_,e⟩ := h true false trivial true rfl
  cases e

-- A total semantic value may persist where its object does not exist.
private def existsAt (w d : Bool) : Prop := w = true ∧ d = true

example : Required (fun _ _ => True) (fun _ : Bool => some true) true
    (fun _ d => d = true) ∧
    ¬ Required (fun _ _ => True) (fun _ : Bool => some true) true existsAt := by
  refine ⟨fun _ _ => ⟨true, rfl, rfl⟩, fun h => ?_⟩
  obtain ⟨_, _, impossible, _⟩ := h false trivial
  cases impossible

-- Keeping designation everywhere still allows the bearer to change.
example : Available (fun _ _ => True) (fun w : Bool => some w) ∧
    ¬ Required (fun _ _ => True) (fun w : Bool => some w) true
      (fun _ d => d = true) := by
  refine ⟨fun _ v _ _ _ => ⟨v, rfl⟩, fun h => ?_⟩
  obtain ⟨_, e, rfl⟩ := h false trivial
  cases e

example : Equivalent (Required (fun _ _ => True) (fun _ : Bool => some true) true)
    (fun g => ∀ v, True → g v true) := by
  apply (required_iff (fun _ _ => True) (fun _ : Bool => some true)).mp _ true true rfl
  exact ⟨fun _ _ _ _ _ a b => Option.some.inj (a.symm.trans b),
    fun _ _ _ _ _ => ⟨true, rfl⟩⟩

end Bearers

section Reports

open Language.PartialDesignation

-- An empty row has no missing bearer even on an empty object domain.
example (g : Unit → Empty → Prop) :
    Required (fun _ _ => False) (fun _ => none) () g := by
  apply (required_iff_guarded ..).mpr
  exact ⟨fun _ h => h.elim, fun _ h => h.elim⟩

-- A gap at the evaluation point does not matter when the only accessible
-- circumstance supplies a bearer. The property of that bearer still matters.
example (g : Bool → Bool → Prop) :
    Required (fun _ v => v = true) bearer false g ↔ g true true := by
  constructor
  · exact fun h => ((required_iff_guarded ..).mp h).1 true rfl true rfl
  · rintro h _ rfl
    exact ⟨true, rfl, h⟩

-- A source gap makes transfer vacuous under the required policy.
-- Under guards the same missing observation defeats transfer.
example :
    let r : Relation Unit := Eq
    let empty : Unit → Option Unit := fun _ => none
    let live : Unit → Option Unit := fun _ => some ()
    let read : Unit → Unit → Unit := fun _ => id
    (∀ p : Unit → Prop, Required r empty () (fun v d => p (read v d)) →
      Required r live () (fun v d => p (read v d))) ∧
    ¬ (∀ p : Unit → Prop, Guarded r empty () (fun v d => p (read v d)) →
      Guarded r live () (fun v d => p (read v d))) := by
  intro r empty live read
  constructor
  · apply (required_transfer_iff r empty () read r live () read).mpr
    intro total
    obtain ⟨_, h⟩ := total () rfl
    cases h
  · intro transfer
    have cover := (guarded_transfer_iff r empty () read r live () read).mp transfer
    obtain ⟨_, _, _, h, _⟩ := cover () ⟨(), (), rfl, rfl, rfl⟩
    cases h

-- Multiple target circumstances can express the same report value.
-- No surjection from source worlds onto target worlds is available here.
example :
    let s : Relation Bool := fun _ _ => True
    let source : Unit → Option Unit := fun _ => some ()
    let target : Bool → Option Bool := some
    let read : Unit → Unit → Bool := fun _ _ => true
    let interpret : Bool → Bool → Bool := fun v d => v == d
    ∀ p : Bool → Prop, Required Eq source () (fun v d => p (read v d)) ↔
      Required s target false (fun v d => p (interpret v d)) := by
  intro s source target read interpret p
  constructor
  · refine (required_transfer_iff Eq source () read s target false interpret).mpr
      (fun _ => ⟨fun v _ => ⟨v, rfl⟩, ?_⟩) p
    rintro _ ⟨v, d, _, h, rfl⟩
    refine ⟨(), (), rfl, rfl, ?_⟩
    have e : v = d := Option.some.inj h
    simp [e, read, interpret]
  · refine (required_transfer_iff s target false interpret Eq source () read).mpr
      (fun _ => ⟨fun _ _ => ⟨(), rfl⟩, ?_⟩) p
    rintro _ ⟨_, _, _, _, rfl⟩
    exact ⟨false, false, trivial, rfl, rfl⟩

end Reports

section Joint

open Language.MaterialInference Letter

example : ∀ T, Closed paired T → T a → T b → T c :=
  fun _ h ha hb => h _ (.inr ⟨ha,hb,rfl⟩)

example : Closed (generated (unary paired)) (fun p => p ≠ c) := by
  rintro p ⟨x,h,k⟩
  exact (singles x p).mp k ▸ h

example : ¬ Closed paired (fun p => p ≠ c) :=
  fun h => h c (.inr ⟨by decide,by decide,rfl⟩) rfl

end Joint

section Recognition

open Language.Uptake

example : Conditions (heard True true .request) ∧ ¬ Recognized (heard True true .request) :=
  ⟨⟨trivial,⟨trivial,trivial⟩,trivial⟩,fun h => by cases (command_iff ..).mp h⟩

example : Recognized (heard False false .command) ∧ ¬ Conditions (heard False false .command) :=
  ⟨(command_iff ..).mpr rfl,fun h => h.2.1.2⟩

example (h : Hearing Unit) (k : Recognized h) : h.live h.intended :=
  ((certain_iff h).mp k).2

end Recognition

end PhilLibTest.MeaningReview
