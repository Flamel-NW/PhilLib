import PhilLib.Language.Character

/-!
# What if the bearer is absent?

Compare total bearer maps with partial maps. The existence-sensitive
reading here leaves designation empty at some circumstances. An alternative
keeps the actual object as semantic value even where it does not exist.
-/

namespace PhilLib.Language.PartialDesignation

open Comparison

variable {W D : Type}

/-- Agreement whenever both ends of an accessible edge have bearers. -/
def Stable (r : Relation W) (b : W → Option D) :=
  ∀ w v, r w v → ∀ x y, b w = some x → b v = some y → x = y

/-- An actual bearer is available at every accessible circumstance. -/
def Available (r : Relation W) (b : W → Option D) :=
  ∀ w v, r w v → ∀ x, b w = some x → ∃ y, b v = some y

/-- Under the modal operator, predicate the property of the local
bearer if there is one. -/
def Guarded (r : Relation W) (b : W → Option D) (w : W) (g : W → D → Prop) :=
  ∀ v, r w v → ∀ y, b v = some y → g v y

/-- Predication of a fixed object, still restricted to circumstances
where the term designates. -/
def Fixed (r : Relation W) (b : W → Option D) (w : W) (x : D) (g : W → D → Prop) :=
  ∀ v, r w v → (∃ y, b v = some y) → g v x

/-- Each accessible circumstance must supply a bearer for predication. -/
def Required (r : Relation W) (b : W → Option D) (w : W) (g : W → D → Prop) :=
  ∀ v, r w v → ∃ y, b v = some y ∧ g v y

/-- Duly matched guards leave only identity across jointly defined
circumstances to be checked. -/
theorem guarded_iff (r : Relation W) :
    Equivalent (Stable (D := D) r)
      (fun b => ∀ w x, b w = some x → Equivalent (Guarded r b w) (Fixed r b w x)) := by
  intro b
  constructor
  · intro s w x hw g
    constructor
    · rintro h v rv ⟨y,hy⟩
      rw [s w v rv x y hw hy]
      exact h v rv y hy
    · intro h v rv y hy
      rw [← s w v rv x y hw hy]
      exact h v rv ⟨y,hy⟩
  · intro e w v rv x y hw hy
    exact (e w x hw (fun _ d => x = d)).mpr (fun _ _ _ => rfl) v rv y hy

/-- Agreement of an existence-requiring narrow scope with unguarded
wide scope adds exactly persistence of availability. -/
theorem required_iff (r : Relation W) :
    Equivalent (fun b : W → Option D => Stable r b ∧ Available r b)
      (fun b => ∀ w x, b w = some x →
        Equivalent (Required r b w) (fun g => ∀ v, r w v → g v x)) := by
  intro b
  constructor
  · rintro ⟨s,a⟩ w x hw g
    constructor
    · intro h v rv
      obtain ⟨y,hy,k⟩ := h v rv
      rwa [s w v rv x y hw hy]
    · intro h v rv
      obtain ⟨y,hy⟩ := a w v rv x hw
      exact ⟨y,hy,s w v rv x y hw hy ▸ h v rv⟩
  · intro e
    constructor
    · intro w v rv x y hw hy
      obtain ⟨z,hz,k⟩ := (e w x hw (fun _ d => x = d)).mpr (fun _ _ => rfl) v rv
      exact k.trans (Option.some.inj (hz.symm.trans hy))
    · intro w v rv x hw
      obtain ⟨z,hz,_⟩ := (e w x hw (fun _ _ => True)).mpr (fun _ _ => trivial) v rv
      exact ⟨z,hz⟩

/-- When the bearer disappears but never changes, the unguarded test fails. -/
theorem disappearance :
    Strict (fun b : Bool → Option Unit =>
      Stable (fun _ _ => True) b ∧ Available (fun _ _ => True) b)
      (Stable (fun _ _ => True)) := by
  have stable (b : Bool → Option Unit) : Stable (fun _ _ => True) b :=
    fun _ _ _ _ _ _ _ => Subsingleton.elim _ _
  apply (Equivalent.strict_conj_iff (Q := Available (fun _ _ => True))
    (fun _ => Iff.rfl)).mpr
  refine ⟨⟨fun w => if w then some () else none, stable _, ?_⟩,
    fun _ => some (), stable _, fun _ _ _ _ _ => ⟨(), rfl⟩⟩
  intro h
  obtain ⟨_,e⟩ := h true false trivial () rfl
  cases e

/-- With total bearers and universal access we recover the existing
de dicto and de re comparison. -/
theorem total_iff :
    Equivalent (fun a : Description W D => Stable (fun _ _ => True) (some ∘ a.bearer))
      (fun a => ∀ w, Equivalent a.Dicto (a.Re w)) := by
  intro a
  rw [Description.scope_iff_rigid a]
  constructor
  · exact fun h w v => h w v trivial _ _ rfl rfl
  · intro h w v _ x y hw hv
    exact (Option.some.inj hw).symm.trans ((h w v).trans (Option.some.inj hv))

/-- Restricting access to identity hides the variation of a total bearer. -/
theorem local_strict :
    Strict (fun b : Bool → Bool => Rigid b)
      (fun b => Stable Eq (some ∘ b)) := by
  have h (b : Bool → Bool) : Stable Eq (some ∘ b) := by
    rintro w _ rfl x y e f
    exact Option.some.inj (e.symm.trans f)
  exact ⟨fun b _ => h b,⟨id,h _,fun k => Bool.false_ne_true (k false true)⟩,
    ⟨fun _ => true,fun _ _ => rfl⟩⟩

/-! ## Translating a report at a fixed context of use

The context has already supplied a partial bearer map. A report tests a
property of the information retained from a circumstance and its bearer.
The two interpretations may use different circumstances and objects.
-/

variable {V E I : Type}

/-- Every accessible circumstance supplies a bearer. This local condition
does not presuppose designation at the point of evaluation. -/
def TotalAt (r : Relation W) (b : W → Option D) (w : W) :=
  ∀ v, r w v → ∃ d, b v = some d

/-- An accessible circumstance with a bearer yields this report value. -/
protected def Realizes (r : Relation W) (b : W → Option D) (w : W) (read : W → D → I) (i : I) :=
  ∃ v d, r w v ∧ b v = some d ∧ read v d = i

/-- A required report adds exactly local totality to the guarded report. -/
theorem required_iff_guarded (r : Relation W) (b : W → Option D) (w : W) (g : W → D → Prop) :
    Required r b w g ↔ Guarded r b w g ∧ TotalAt r b w := by
  constructor
  · intro h
    constructor
    · intro v hv d hd
      obtain ⟨e, he, p⟩ := h v hv
      exact Option.some.inj (he.symm.trans hd) ▸ p
    · intro v hv
      obtain ⟨d, hd, _⟩ := h v hv
      exact ⟨d, hd⟩
  · rintro ⟨test, total⟩ v hv
    obtain ⟨d, hd⟩ := total v hv
    exact ⟨d, hd, test v hv d hd⟩

private theorem guarded_realizes (r : Relation W) (b : W → Option D) (w : W)
    (read : W → D → I) (p : I → Prop) :
    Guarded r b w (fun v d => p (read v d)) ↔ Implies (PartialDesignation.Realizes r b w read) p := by
  constructor
  · rintro h _ ⟨v, d, hv, hd, rfl⟩
    exact h v hv d hd
  · exact fun h v hv d hd => h _ ⟨v, d, hv, hd, rfl⟩

variable (r : Relation W) (b : W → Option D) (w : W) (read : W → D → I)
  (s : Relation V) (c : V → Option E) (u : V) (interpret : V → E → I)

/-- All guarded reports transfer precisely when every target value occurs
in the source. Exchanging the two interpretations tests reflection. -/
theorem guarded_transfer_iff :
    (∀ p : I → Prop, Guarded r b w (fun v d => p (read v d)) →
      Guarded s c u (fun v d => p (interpret v d))) ↔
    ∀ i, PartialDesignation.Realizes s c u interpret i → PartialDesignation.Realizes r b w read i := by
  exact (forall_congr' fun p => imp_congr (guarded_realizes r b w read p)
    (guarded_realizes s c u interpret p)).trans universal_iff_subset

/-- A gap in the source defeats every required report, so transfer then
imposes no coverage condition. With a total source the target must also
be total, and guarded coverage is necessary and sufficient. -/
theorem required_transfer_iff :
    (∀ p : I → Prop, Required r b w (fun v d => p (read v d)) →
      Required s c u (fun v d => p (interpret v d))) ↔
    (TotalAt r b w → TotalAt s c u ∧
      ∀ i, PartialDesignation.Realizes s c u interpret i → PartialDesignation.Realizes r b w read i) := by
  refine Iff.trans (forall_congr' fun _ => imp_congr
    (required_iff_guarded r b w _) (required_iff_guarded s c u _)) ?_
  constructor
  · intro transfer total
    refine ⟨(transfer (fun _ => True) ⟨fun _ _ _ _ => trivial, total⟩).2, ?_⟩
    exact (guarded_transfer_iff r b w read s c u interpret).mp
      fun p h => (transfer p ⟨h, total⟩).1
  · rintro h p ⟨test, total⟩
    obtain ⟨live, cover⟩ := h total
    exact ⟨(guarded_transfer_iff r b w read s c u interpret).mpr cover p test, live⟩

end PhilLib.Language.PartialDesignation
