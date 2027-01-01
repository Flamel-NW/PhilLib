import PhilLib.Logic.ConditionalExpressibility

/-! Keep track of what changes when a conditional test exposes a tie. -/

namespace PhilLibTest.ConditionalExpressibility
open PhilLib PhilLib.CK PhilLib.Counterfactual

-- With no letters, falsity and implication still produce tests. All pass.
-- probe: ck_no_letters
example {W : Type} (s : Selection W) (w : W) (a : Intension W)
    (v : Empty → Intension W) : CEMFor (propTests s v) s w a :=
  (cemFor_propositional_iff s v w a).mpr fun i => i.elim

-- Even the full language passes on an impossible antecedent by vacuity.
-- probe: ck_impossible
example {A W : Type} (r : W → W → Nat) (w : W) (v : A → Intension W) :
    CEMFor (eval (closest r) v) (closest r) w (fun _ => False) :=
  fun _ => .inl fun _ h => h.1.elim

open PhilLib.CK.FourWorlds
open Site TestLetter

-- Change only the interpretation of q at x. The propositional fragment
-- can now expose the very same tie without any nesting.
-- probe: ck_changed_letter
example :
    let v : TestLetter → Intension Site
      | p => valuation p
      | q => fun z => valuation q z ∨ z = x
    ¬ CEMFor (propTests (closest rankAt) v) (closest rankAt) t (valuation p) := by
  intro v h
  have atoms := (cemFor_propositional_iff _ _ _ _).mp h
  have same := (cemFor_iff _ _ _ _).mp atoms x y
    ((outer_row x).mpr (.inl rfl)) ((outer_row y).mpr (.inr rfl)) q
  simp [v, valuation] at same

-- No conditional-free formula can reproduce the inner test even on the
-- two selected worlds. The alphabet and its interpretation stay fixed.
-- probe: ck_no_replacement
example : ¬ ∃ f : Formula TestLetter, f.ConditionalFree ∧
    ∀ z, closest rankAt t (valuation p) z →
      (eval (closest rankAt) valuation f z ↔ eval (closest rankAt) valuation inner z) := by
  rintro ⟨f, hf, agrees⟩
  have hx := (outer_row x).mpr (.inl rfl)
  have hy := (outer_row y).mpr (.inr rfl)
  have same := (cemFor_iff _ _ _ _).mp nested_failure.1 x y hx hy ⟨f, hf⟩
  exact nested_split.2 ((agrees y hy).mp (same.mp ((agrees x hx).mpr nested_split.1)))

-- Swap the ranks of t and u at y. Strict centering and
-- the outer tie survive, but now every CK formula agrees at x and y.
-- probe: ck_same_preference
example :
    let r : Site → Site → Nat
      | y, t => 1
      | y, u => 2
      | a, b => rankAt a b
    Center r ∧ (∀ z, closest r t (valuation p) z ↔ z = x ∨ z = y) ∧
      CEMFor (eval (closest r) valuation) (closest r) t (valuation p) := by
  intro r
  have center : Center r := by
    intro a b
    cases a <;> cases b <;> simp [r, rankAt]
  refine ⟨center, outer_row, ?_⟩
  have atoms (i : TestLetter) : valuation i x ↔ valuation i y := by cases i <;> simp [valuation]
  have outside : ∀ z, z ≠ x → z ≠ y → r x z = r y z := by
    intro z
    cases z <;> simp [r, rankAt]
  have agree := agree_of_center center atoms outside
  apply (cemFor_iff _ _ _ _).mpr
  intro a b ha hb f
  rcases ha.1 with rfl | rfl <;> rcases hb.1 with rfl | rfl
  · exact Iff.rfl
  · exact agree f
  · exact (agree f).symm
  · exact Iff.rfl

-- Keep the same outside ranks, but let x tie with t at its own center.
-- Weak centering allows the tautological antecedent to expose this tie.
-- probe: ck_weak_center
example :
    let r : Site → Site → Nat
      | y, t | x, x => 1
      | y, u => 2
      | a, b => rankAt a b
    let f : Formula TestLetter := .would (.imp .bot .bot) (.atom p)
    WeakCenter r ∧ (∀ z, z ≠ x → z ≠ y → r x z = r y z) ∧
      ¬ eval (closest r) valuation f x ∧ eval (closest r) valuation f y := by
  intro r f
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    cases a <;> cases b <;> decide
  · intro z
    cases z <;> simp [r, rankAt]
  · intro h
    have bad : valuation p t := h t ⟨id, fun z _ => by cases z <;> decide⟩
    simp [valuation] at bad
  · intro z hz
    have le := hz.2 y id
    cases z <;> simp [r, rankAt] at le
    exact Or.inr rfl

end PhilLibTest.ConditionalExpressibility
