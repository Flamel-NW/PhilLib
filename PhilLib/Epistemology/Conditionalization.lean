import PhilLib.Epistemology.Credence

/-!
# Conditionalization as a constraint on a pair of books

The new evidence is certain, exhaustive and has positive prior mass.
Unreduced rational reports are compared by cross multiplication. A coherent
prior need not have full support, and a coherent posterior need not be the
conditionalization of the prior.
-/

namespace PhilLib.Credence

open Comparison Agreement

variable {W : Type} {b c d : Book W} {e f : Event W}

/-- All event prices agree after adjusting for the two units of account. -/
def Agree (b c : Book W) :=
  ∀ a, b.quote a * c.scale = c.quote a * b.scale

/-- The posterior assigns probability one to the evidence. -/
def Certain (e : Event W) (c : Book W) := c.quote e = c.scale

/-- Exact conditionalization, with a separate positive-probability condition. -/
def Update (b : Book W) (e : Event W) (c : Book W) :=
  0 < b.quote e ∧ ∀ a, c.quote a * b.quote e = b.quote (meet a e) * c.scale

/-- The old relative prices are preserved on all parts of the evidence.
Cross products include subevents whose individual prices vanish. -/
def Ratios (b : Book W) (e : Event W) (c : Book W) :=
  ∀ a f, c.quote (meet a e) * b.quote (meet f e) =
    c.quote (meet f e) * b.quote (meet a e)

/-- An update in units of the evidence price. -/
def condition (b : Book W) (e : Event W) (p : 0 < b.quote e) : Book W :=
  ⟨b.quote e, p, fun a => b.quote (meet a e)⟩

/-- A posterior is an update exactly when it agrees with the canonical one. -/
theorem update_iff (b : Book W) (e : Event W) (p : 0 < b.quote e) :
    Equivalent (Update b e) (fun c => Agree c (condition b e p)) :=
  fun _ => ⟨And.right, fun q => ⟨p, q⟩⟩

/-- The explicit conditional book always satisfies the update equation. -/
theorem condition_update (b : Book W) (e : Event W) (p : 0 < b.quote e) :
    Update b e (condition b e p) := ⟨p, fun _ => rfl⟩

/-- The common evidence factor cancels, proving uniqueness up to scale. -/
theorem unique (u : Update b e c) (v : Update b e d) : Agree c d := by
  intro a
  apply Nat.mul_right_cancel u.1
  calc
    c.quote a * d.scale * b.quote e = c.quote a * b.quote e * d.scale := by ac_rfl
    _ = d.quote a * b.quote e * c.scale := by rw [u.2, v.2]; ac_rfl
    _ = d.quote a * c.scale * b.quote e := by ac_rfl

/-- Update takes coherent priors to coherent posteriors. -/
theorem coherent_update (h : Coherent b) (u : Update b e c) : Coherent c := by
  have fullmeet : meet full e = e := by funext x; simp [meet, full]
  constructor
  · apply Nat.mul_right_cancel u.1
    rw [u.2, fullmeet, Nat.mul_comm]
  · intro a f af
    have sep : Apart (meet a e) (meet f e) := by
      intro x ha hf
      exact af x (Bool.and_eq_true_iff.mp ha).1 (Bool.and_eq_true_iff.mp hf).1
    have dist : meet (union a f) e = union (meet a e) (meet f e) := by
      funext x
      cases z : e x <;> simp [meet, union, z]
    apply Nat.mul_right_cancel u.1
    rw [Nat.add_mul, u.2, u.2 a, u.2 f, dist, h.add _ _ sep, Nat.add_mul]

/-- An update confers certainty on the evidence. -/
theorem update_certain (u : Update b e c) : Certain e c := by
  have a : meet e e = e := by funext x; simp [meet]
  apply Nat.mul_right_cancel u.1
  rw [u.2, a, Nat.mul_comm]

/-- Prior zeros persist, including zero probability assigned to a true possibility. -/
theorem preserve_zero (h : Coherent b) (u : Update b e c) (z : b.quote f = 0) :
    c.quote f = 0 := by
  have le := monotone h (e := meet f e) (f := f) fun _ a => (Bool.and_eq_true_iff.mp a).1
  rw [z] at le
  apply Nat.mul_right_cancel u.1
  rw [u.2, Nat.eq_zero_of_le_zero le, Nat.zero_mul, Nat.zero_mul]

/-- A certain event can be conjoined with any proposition without changing its price. -/
theorem certain_meet (h : Coherent c) (s : Certain e c) (a : Event W) :
    c.quote (meet a e) = c.quote a := by
  have alt := complement h e
  unfold Certain at s
  have d : Apart (meet a e) (meet a (outside e)) := by
    intro x t k
    have v := (Bool.and_eq_true_iff.mp t).2
    simp [meet, outside, v] at k
  have same : union (meet a e) (meet a (outside e)) = a := by
    funext x
    cases u : e x <;> simp [union, meet, outside, u]
  have le := monotone h (e := meet a (outside e)) (f := outside e)
    fun _ t => (Bool.and_eq_true_iff.mp t).2
  have sum := h.add _ _ d
  rw [same] at sum
  omega

/-- Conditioning rescales all surviving prices by one common factor. -/
theorem update_ratios (u : Update b e c) : Ratios b e c := by
  intro a f
  have collapse (x : Event W) : meet (meet x e) e = meet x e := by
    funext w
    cases v : e w <;> simp [meet, v]
  apply Nat.mul_right_cancel u.1
  rw [Nat.mul_right_comm, u.2, collapse, Nat.mul_right_comm (c.quote _), u.2, collapse]
  ac_rfl

/-- Among coherent posteriors, certainty and preservation of relative prices
are jointly equivalent to conditionalization on positive evidence. -/
theorem ratios_iff (b : Book W) (e : Event W) (p : 0 < b.quote e) :
    Equivalent (restrict Coherent (Update b e))
      (restrict Coherent (fun c => Certain e c ∧ Ratios b e c)) := by
  intro m
  refine ⟨fun u => ⟨update_certain u, update_ratios u⟩, ?_⟩
  rintro ⟨s, r⟩
  refine ⟨p, fun a => ?_⟩
  have eq : meet full e = e := by funext x; simp [meet, full]
  have t := r a full
  unfold Certain at s
  rw [eq, certain_meet m.property s a, s, Nat.mul_comm m.val.scale] at t
  exact t

/-- Two successful successive updates agree with conditioning on the conjunction.
The conjunction's positive prior mass follows from the update assumptions. -/
theorem successive (u : Update b e c) (v : Update c f d) : Update b (meet f e) d := by
  have t := Nat.mul_pos v.1 u.1
  rw [u.2] at t
  refine ⟨Nat.pos_of_mul_pos_right t, fun a => ?_⟩
  have assoc : meet a (meet f e) = meet (meet a f) e := by
    funext x
    simp [meet, Bool.and_assoc]
  apply Nat.mul_right_cancel c.positive
  calc
    d.quote a * b.quote (meet f e) * c.scale =
        d.quote a * (b.quote (meet f e) * c.scale) := Nat.mul_assoc _ _ _
    _ = d.quote a * c.quote f * b.quote e := by rw [← u.2, Nat.mul_assoc]
    _ = c.quote (meet a f) * b.quote e * d.scale := by rw [v.2, Nat.mul_right_comm]
    _ = b.quote (meet a (meet f e)) * d.scale * c.scale := by rw [u.2, assoc]; ac_rfl

/-- The order of the two certain observations makes no difference whenever
both update sequences are defined. -/
theorem order_independent {c' d' : Book W}
    (u : Update b e c) (v : Update c f d)
    (u' : Update b f c') (v' : Update c' e d') : Agree d d' := by
  have t := successive u' v'
  have comm : meet e f = meet f e := by funext x; simp [meet, Bool.and_comm]
  rw [comm] at t
  exact unique (successive u v) t

/-- Two coherent updates of the same book agree on every event exactly
when each makes the other's evidence certain. No knowledge operator enters
this test. The two evidence events need not be identical. -/
theorem Update.agree_iff (u : Update b e c) (v : Update b f d)
    (hc : Coherent c) (hd : Coherent d) :
    Agree c d ↔ Certain f c ∧ Certain e d := by
  have stay {q : Book W} {a : Event W} (h : Coherent q) (s : Certain a q) :
      Update q a q := by
    refine ⟨s.symm ▸ q.positive, fun t => ?_⟩
    rw [certain_meet h s, show q.quote a = q.scale from s]
  constructor
  · intro agree
    have hc' := agree f
    have hd' := agree e
    rw [show d.quote f = d.scale from update_certain v, Nat.mul_comm d.scale] at hc'
    rw [show c.quote e = c.scale from update_certain u, Nat.mul_comm c.scale] at hd'
    exact ⟨Nat.mul_right_cancel d.positive hc', Nat.mul_right_cancel c.positive hd'.symm⟩
  · rintro ⟨sf, se⟩
    exact order_independent u (stay hc sf) v (stay hd se)

/-- An update makes a second observation certain exactly when intersecting
with that observation preserves the old price of the evidence. -/
theorem Update.certain_iff (u : Update b e c) (f : Event W) :
    Certain f c ↔ b.quote (meet f e) = b.quote e := by
  constructor
  · intro s
    apply Nat.mul_right_cancel c.positive
    rw [← u.2, show c.quote f = c.scale from s, Nat.mul_comm]
  · intro h
    apply Nat.mul_right_cancel u.1
    rw [u.2, h, Nat.mul_comm]

/-- Replacing the evidence preserves a given update iff its intersection
with the old evidence has the full prior price of each. Positivity of the
replacement follows, so null alternatives are covered by the test. -/
theorem Update.change_iff (u : Update b e c) (hb : Coherent b) (f : Event W) :
    Update b f c ↔
      b.quote (meet f e) = b.quote e ∧ b.quote (meet f e) = b.quote f := by
  have comm : meet f e = meet e f := by funext x; simp [meet, Bool.and_comm]
  constructor
  · intro v
    exact ⟨(u.certain_iff f).mp (update_certain v),
      comm.symm ▸ (v.certain_iff e).mp (update_certain u)⟩
  · rintro ⟨he, hf⟩
    have pos : 0 < b.quote f := by rw [← hf, he]; exact u.1
    have v := condition_update b f pos
    rw [comm] at hf
    exact (update_iff b f pos c).mpr
      ((u.agree_iff v (coherent_update hb u) (coherent_update hb v)).mpr
        ⟨(u.certain_iff f).mpr he, (v.certain_iff e).mpr hf⟩)

/-- Re-express the mass of an intersection using the event-restricted weights
in the agreement module. -/
theorem joint_mass (w : W → Nat) (a e : Event W) (xs : List W) :
    mass w (meet a e) xs = mass (fun x => if a x then w x else 0) e xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [mass, mass, ih]
    cases u : a x <;> cases v : e x <;> simp [meet, u, v]

/-- Conditioning the prior on a signal cell gives precisely the agent's
posterior report in the agreement model. -/
theorem posterior_iff (μ : Prior W) (A : Partition W) (a : Event W) (x : W) :
    Equivalent (fun q => Posterior μ A a q x)
      (fun q => let c := condition (priorBook μ x) (A.cell x) (cell_positive μ A x)
                c.quote a * q.den = c.scale * q.num) := by
  intro q
  change Balanced μ a q (A.cell x) ↔
    mass μ.weight (meet a (A.cell x)) μ.states * q.den = mass μ.weight (A.cell x) μ.states * q.num
  rw [joint_mass]
  exact Iff.rfl

/-- With positive weight at every state, the entire posterior book
determines the observed cell. Equality of a single reported rate is weaker. -/
theorem cell_agree_iff (μ : Prior W) (A B : Partition W) (x : W) :
    Agree (condition (priorBook μ x) (A.cell x) (cell_positive μ A x))
      (condition (priorBook μ x) (B.cell x) (cell_positive μ B x)) ↔
      A.cell x = B.cell x := by
  have u := condition_update (priorBook μ x) (A.cell x) (cell_positive μ A x)
  have v := condition_update (priorBook μ x) (B.cell x) (cell_positive μ B x)
  have sub {a t : Event W} {q : Book W} (up : Update (priorBook μ x) a q)
      (s : Certain t q) (y : W) (ha : a y = true) : t y = true := by
    have z := complement (coherent_update (coherent_prior μ x) up) t
    unfold Certain at s
    have zeroPrice : q.quote (outside t) = 0 := by omega
    have h := up.2 (outside t)
    rw [zeroPrice, Nat.zero_mul] at h
    cases hy : t y with
    | true => rfl
    | false =>
      have pos := mass_positive μ (meet (outside t) a) (x := y)
        (by simp [meet, outside, hy, ha])
      exact (Nat.ne_of_gt (Nat.mul_pos pos q.positive) h.symm).elim
  constructor
  · intro eq
    obtain ⟨sf, se⟩ := (u.agree_iff v (coherent_update (coherent_prior μ x) u)
      (coherent_update (coherent_prior μ x) v)).mp eq
    funext y
    exact Bool.eq_iff_iff.mpr ⟨sub u sf y, sub v se y⟩
  · intro same
    apply unique u
    rw [same]
    exact v

/-- Three equally weighted possibilities. -/
def three : Space (Option Bool) :=
  ⟨[none, some false, some true], by decide, by intro x; cases x with
    | none => decide
    | some b => cases b <;> decide⟩

/-- Initially each possibility has probability one third. -/
def flat : Book (Option Bool) := weighted three (fun _ => 1) (by
  change 0 < 3
  decide)

/-- The evidence rules out just the third possibility. -/
def news : Event (Option Bool) := fun x => !(x.getD false)

/-- All the mass goes to the first possibility. -/
def concentrated : Book (Option Bool) := weighted three (fun x => if x = none then 1 else 0)
  (by change 0 < 1; decide)

/-- A coherent posterior certain of the evidence can still violate the prior ratios. -/
theorem update_strict :
    Strict (Update flat news) (fun q => Coherent q ∧ Certain news q) := by
  refine ⟨fun _ u => ⟨coherent_update (coherent_weighted _ _ _) u, update_certain u⟩,
    ⟨concentrated, ⟨coherent_weighted _ _ _, rfl⟩, ?_⟩,
    _, condition_update flat news (by change 0 < 2; decide)⟩
  intro u
  have t := u.2 (atom none)
  change 1 * 2 = 1 * 1 at t
  contradiction

/-- A positive posterior for a formerly null possibility is individually
coherent, but conflicts with conditioning that same prior on positive evidence. -/
theorem dogmatic_conflict :
    Conflict (restrict Coherent (Update concentrated news))
      (restrict Coherent (fun q => 0 < q.quote (atom (some false)))) := by
  have u := condition_update concentrated news (by change 0 < 1; decide)
  refine ⟨⟨⟨_, coherent_update (coherent_weighted _ _ _) u⟩, u⟩,
    ⟨⟨flat, coherent_weighted _ _ _⟩, by change 0 < 1; decide⟩, ?_⟩
  rintro ⟨q, update, pos⟩
  exact Nat.ne_of_gt pos (preserve_zero (coherent_weighted _ _ _) update rfl)

end PhilLib.Credence
