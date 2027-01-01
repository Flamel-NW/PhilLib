import PhilLib.Epistemology.Conditionalization

/-! Two observers can agree on a forecast while retaining different evidence. -/

namespace Downstream.Evidence

open PhilLib.Credence PhilLib.Agreement

-- Refining evidence while preserving its price preserves the update.
example {W : Type} {b c : Book W} {e f : Event W} (h : Coherent b)
    (u : Update b e c) (sub : ∀ w, f w = true → e w = true) :
    Update b f c ↔ b.quote f = b.quote e := by
  have restricts : meet f e = f := by
    funext w
    cases t : f w with
    | false => simp [meet, t]
    | true => simp [meet, t, sub w t]
  rw [u.change_iff h, restricts, and_iff_left rfl]

-- Two states produce the same signal, but this prior gives all its
-- weight to the first state. Retaining only the second blocks updating.
example : let c := condition concentrated news (by change 0 < 1; decide)
    Update concentrated (atom none) c ∧ Certain news c ∧
      ¬ ∃ d, Update concentrated (atom (some false)) d := by
  intro c
  have u : Update concentrated news c := condition_update ..
  exact ⟨(u.change_iff (coherent_weighted _ _ _) _).mpr ⟨rfl, rfl⟩,
    update_certain u, fun ⟨_, v⟩ => Nat.lt_irrefl 0 v.1⟩

private def fair : Prior (Bool × Bool) where
  states := [(false, false), (false, true), (true, false), (true, true)]
  nodup := by decide
  complete := by rintro ⟨x, y⟩ <;> cases x <;> cases y <;> decide
  weight _ := 1
  positive _ := by decide

private def left : Partition (Bool × Bool) := observe Prod.fst
private def right : Partition (Bool × Bool) := observe Prod.snd
private def matchesBits (w : Bool × Bool) := w.1 == w.2
private def half : Rate := ⟨1, 2, by decide, by decide⟩
private def quarters : Rate := ⟨2, 4, by decide, by decide⟩

-- The reports of the probability of matching are common knowledge.
-- The two cells still disagree on which first bits are possible.
example (x : Bool × Bool) :
    Common left right (fun y => Posterior fair left matchesBits half y ∧
      Posterior fair right matchesBits quarters y) x ∧ Same half quarters ∧
    ¬ Agree (condition (priorBook fair x) (left.cell x) (cell_positive fair left x))
      (condition (priorBook fair x) (right.cell x) (cell_positive fair right x)) := by
  have reports : Common left right (fun y => Posterior fair left matchesBits half y ∧
      Posterior fair right matchesBits quarters y) x := by
    refine ⟨fun _ => true, rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, ?_⟩
    rintro ⟨i, j⟩ _
    cases i <;> cases j <;> exact ⟨rfl, rfl⟩
  refine ⟨reports, agreement fair left right matchesBits half quarters reports, fun eq => ?_⟩
  have bad := congrFun ((cell_agree_iff fair left right x).mp eq) (!x.1, x.2)
  rcases x with ⟨i, j⟩
  cases i <;> cases j <;> exact Bool.false_ne_true bad

-- Weakening the common-knowledge premise can even lose agreement on one rate.
open PhilLib.Agreement.Example in
example : Mutual alice bob reports State.middle ∧ ¬ Same high low ∧
    ¬ Common alice bob reports State.middle :=
  ⟨mutual_disagreement.1, mutual_disagreement.2,
    fun h => mutual_disagreement.2 (agreement prior alice bob target high low h)⟩

end Downstream.Evidence
