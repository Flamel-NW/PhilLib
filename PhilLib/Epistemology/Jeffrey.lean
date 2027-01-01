import PhilLib.Epistemology.Conditionalization

/-!
# Probability kinematics for a binary partition

The old prices of both answers are positive. Posterior cell weights may
change, subject to preservation of the conditional distribution inside
each surviving answer. A discarded cell contributes zero to the mixture.
-/

namespace PhilLib.Credence
open Comparison
variable {W : Type} {b c : Book W} {e : Event W}

/-- Each event retains its old conditional price inside one answer.
A zero posterior mass need not define a posterior conditional. -/
def StableCell (b : Book W) (e : Event W) (c : Book W) :=
  ∀ a, c.quote (meet a e) * b.quote e = b.quote (meet a e) * c.quote e

/-- Rigidity on both cells, allowing the posterior probability of each to vary. -/
def Rigid (b : Book W) (e : Event W) (c : Book W) :=
  StableCell b e c ∧ StableCell b (outside e) c

/-- Jeffrey's two-answer equation with both denominators cleared. -/
def Mixture (b : Book W) (e : Event W) (c : Book W) :=
  ∀ a, c.quote a * b.quote e * b.quote (outside e) =
    b.quote (meet a e) * c.quote e * b.quote (outside e) +
    b.quote (meet a (outside e)) * c.quote (outside e) * b.quote e

/-- The earlier ratio test is exactly cell stability when the old cell is live. -/
theorem stable_ratios (b : Book W) (e : Event W) (pos : 0 < b.quote e) :
    Equivalent (StableCell b e) (Ratios b e) := by
  intro c
  constructor
  · intro h a f
    apply Nat.mul_right_cancel pos
    rw [Nat.mul_right_comm, h a, Nat.mul_right_comm (c.quote _), h f]
    ac_rfl
  · intro h a
    have m : meet full e = e := by funext x; simp [meet, full]
    simpa only [m, Nat.mul_comm (c.quote e)] using h a full

/-- The forward calculation needs a posterior split along this partition
only. At a null prior cell the cleared identity can lose information. -/
theorem Rigid.mixture (h : Rigid b e c)
    (split : ∀ a, c.quote a = c.quote (meet a e) + c.quote (meet a (outside e))) :
    Mixture b e c := by
  intro a
  rw [split a, Nat.add_mul, Nat.add_mul, h.1 a, Nat.mul_right_comm (c.quote _), h.2 a]

-- On coherent priors both cross terms vanish by the empty-event law.
-- For arbitrary quotes they can instead be eliminated by testing whole cells.
private theorem recoverCells (h : Mixture b e c)
    (leftZero : b.quote (fun _ => false) * c.quote (outside e) * b.quote e = 0)
    (rightZero : b.quote (fun _ => false) * c.quote e * b.quote (outside e) = 0) :
    (0 < b.quote (outside e) → StableCell b e c) ∧
    (0 < b.quote e → StableCell b (outside e) c) := by
  have same (a f : Event W) : meet (meet a f) f = meet a f := by
    funext x
    cases t : f x <;> simp [meet, t]
  have left (a : Event W) : meet (meet a e) (outside e) = fun _ => false := by
    funext x
    cases t : e x <;> simp [meet, outside, t]
  have right (a : Event W) : meet (meet a (outside e)) e = fun _ => false := by
    funext x
    cases t : e x <;> simp [meet, outside, t]
  constructor
  · intro live a
    apply Nat.mul_right_cancel live
    simpa only [same, left, leftZero, Nat.add_zero] using h (meet a e)
  · intro live a
    apply Nat.mul_right_cancel live
    rw [Nat.mul_right_comm]
    simpa only [same, right, rightZero, Nat.zero_add] using h (meet a (outside e))

/-- Testing a whole cell kills its cross term even for unnormalized quotes.
Recovering each cleared cell equation needs cancellation of the opposite
old weight only. This gives no conditional probability on a null cell. -/
theorem Mixture.stableCells (h : Mixture b e c) :
    (0 < b.quote (outside e) → StableCell b e c) ∧
    (0 < b.quote e → StableCell b (outside e) c) := by
  have same (f : Event W) : meet f f = f := by funext x; simp [meet]
  have left : meet e (outside e) = fun _ => false := by
    funext x
    cases t : e x <;> simp [meet, outside, t]
  have right : meet (outside e) e = fun _ => false := by
    funext x
    cases t : e x <;> simp [meet, outside, t]
  apply recoverCells h
  · have vanish := h e
    rw [same, left, Nat.mul_comm (c.quote e)] at vanish
    exact Nat.add_left_cancel (vanish.symm.trans (Nat.add_zero _).symm)
  · have vanish := h (outside e)
    rw [same, right, Nat.mul_right_comm, Nat.mul_comm (c.quote (outside e))] at vanish
    exact Nat.add_right_cancel (vanish.symm.trans (Nat.zero_add _).symm)
/-- On coherent posteriors the two cell constraints are necessary and sufficient
for the mixture equation, including zero posterior weights. Coherence
supplies the posterior split and the prior empty-event law. -/
theorem mixture_iff (b : Book W) (e : Event W) (hb : Coherent b)
    (yes : 0 < b.quote e) (no : 0 < b.quote (outside e)) :
    Equivalent (restrict Coherent (Rigid b e)) (restrict Coherent (Mixture b e)) := by
  rintro ⟨c, hc⟩
  change Rigid b e c ↔ Mixture b e c
  constructor
  · intro h
    apply h.mixture
    intro a
    have eq : union (meet a e) (meet a (outside e)) = a := by
      funext x
      cases t : e x <;> simp [union, meet, outside, t]
    rw [← hc.add, eq]
    intro x u v
    simp [meet, outside, (Bool.and_eq_true_iff.mp u).2] at v
  · intro h
    have cells := recoverCells h (by rw [zero hb, Nat.zero_mul, Nat.zero_mul])
      (by rw [zero hb, Nat.zero_mul, Nat.zero_mul])
    exact ⟨cells.1 no, cells.2 yes⟩

/-- Ordinary conditionalization is precisely rigidity plus certainty of one answer. -/
theorem sharp_iff (b : Book W) (e : Event W) (pos : 0 < b.quote e) :
    Equivalent (restrict Coherent (Update b e))
      (restrict Coherent (fun c => Rigid b e c ∧ Certain e c)) := by
  rintro ⟨c, hc⟩
  change Update b e c ↔ Rigid b e c ∧ Certain e c
  constructor
  · intro u
    refine ⟨⟨(stable_ratios b e pos c).mpr (update_ratios u), ?_⟩, update_certain u⟩
    have z : c.quote (outside e) = 0 := by
      have h := complement hc e
      have t : c.quote e = c.scale := update_certain u
      omega
    intro a
    have le := monotone hc (e := meet a (outside e)) (f := outside e)
      fun _ t => (Bool.and_eq_true_iff.mp t).2
    rw [z] at le
    rw [z, Nat.eq_zero_of_le_zero le, Nat.zero_mul, Nat.mul_zero]
  · exact fun h => (ratios_iff b e pos ⟨c, hc⟩).mpr
      ⟨h.2, (stable_ratios b e pos c).mp h.1.1⟩

/-- Increasing the probability of the news from two thirds to four fifths
preserves both within-cell distributions without producing certainty. -/
theorem sharp_strict :
    Strict (restrict Coherent (Update flat news)) (restrict Coherent (Rigid flat news)) := by
  have pos : 0 < flat.quote news := by change 0 < 2; decide
  let q := weighted three (fun x => if news x then 2 else 1) (by change 0 < 5; decide)
  let yes := condition_update flat news pos
  let live : {q // Coherent q} :=
    ⟨_, coherent_update (coherent_weighted _ _ _) yes⟩
  refine (Equivalent.strict_conj_iff (Q := restrict Coherent (Certain news))
    (sharp_iff flat news pos)).mpr ⟨⟨⟨q, coherent_weighted _ _ _⟩, ?_, ?_⟩,
      live, (sharp_iff flat news pos live).mp yes⟩
  · change Rigid flat news q
    constructor <;> intro a <;>
      cases h : a none <;> cases k : a (some false) <;> cases j : a (some true) <;>
      simp [q, weighted, three, flat, Agreement.mass, full, meet, news, outside, h, k, j]
  · intro h
    change 4 = 5 at h
    contradiction

end PhilLib.Credence
