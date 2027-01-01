import PhilLib.Metaphysics.FissionScope

/-!
# Which memory links have an eligible causal history?

An arrow from an earlier experience to a later apparent memory records
candidate evidence. Eligibility of the causal route is a separate input.
We screen individual links before forming chains. Person labels enter only
when testing whether the resulting continuity could serve as a criterion.
-/

namespace PhilLib.PersonalIdentity.MemoryEvidence

open Comparison FissionScope
variable {S : Type} {date : S → Nat} {M C D : Relation S}

/-- Evidence and causal eligibility must concern the same pair of stages. -/
def qualified (M C : Relation S) : Relation S := fun x y => M x y ∧ C x y

/-- A stricter causal requirement preserves any solution to the sufficiency
problem, even when it removes the only chain between two stages. -/
theorem fits_of_refinement (stricter : ∀ x y, M x y → D x y → C x y)
    (h : Fits date (Continuous (qualified M C))) :
    Fits date (Continuous (qualified M D)) := by
  obtain ⟨p, s, hp⟩ := (fits_continuous date _).mpr h
  exact (fits_continuous date _).mp ⟨p, s, fun x y e =>
    hp x y ⟨e.1, stricter x y e.1 e.2⟩⟩

/-- Testing every eligibility policy for sufficiency amounts to testing the
whole evidence graph. The unrestricted policy is among those tested. -/
theorem fits_all_iff (date : S → Nat) :
    Equivalent (fun M => ∀ C, Fits date (Continuous (qualified M C))) (Fits date) := by
  intro M
  have all : qualified M (fun _ _ => True) = M := by
    funext x y
    simp [qualified]
  constructor
  · intro h
    exact (fits_continuous date M).mpr (all ▸ h (fun _ _ => True))
  · intro h C
    apply fits_of_refinement (C := fun _ _ => True) (fun _ _ _ _ => trivial)
    rw [all]
    exact (fits_continuous date M).mp h

private theorem peers_equal {x y : S} (h : Exact date (Continuous C))
    (linked : Walk C x y) (xy : ¬ Continuous C x y) (yx : ¬ Continuous C y x) : x = y := by
  obtain ⟨p, s, hp, complete⟩ := h
  have eq := linked.equal ((preserves_iff C p).mpr hp)
  rcases Nat.lt_trichotomy (date x) (date y) with lt | same | lt
  · exact (xy (complete x y lt eq)).elim
  · exact s x y same eq
  · exact (yx (complete y x lt eq.symm)).elim

/-- On forward evidence, every causal policy permits an exact representation
of continuity precisely for a partial injection. Different policies may use
different labels. The necessity proof isolates common sources and targets,
including rival links spanning different numbers of dates. -/
theorem exact_all_iff (date : S → Nat) :
    Equivalent (restrict (Forward date) (fun M => ∀ C, Exact date (Continuous (qualified M C))))
      (restrict (Forward date) (fun M =>
        (∀ a b c, M a b → M a c → b = c) ∧ (∀ a b c, M a c → M b c → a = b))) := by
  rintro ⟨M, f⟩
  constructor
  · intro h
    constructor
    · intro a b c ab ac
      let source : Relation S := fun x _ => x = a
      have only {x y} (path : Continuous (qualified M source) x y) : x = a := by
        induction path with
        | direct e => exact e.2
        | extend _ _ ih => exact ih
      exact peers_equal (h source) (.forth (.back .start ⟨ab, rfl⟩) ⟨ac, rfl⟩)
        (fun path => (Nat.ne_of_lt (f a b ab)) (congrArg date (only path).symm))
        (fun path => (Nat.ne_of_lt (f a c ac)) (congrArg date (only path).symm))
    · intro a b c ac bc
      let target : Relation S := fun _ y => y = c
      have only {x y} (path : Continuous (qualified M target) x y) : y = c := by
        cases path with
        | direct e | extend _ e => exact e.2
      exact peers_equal (h target) (.back (.forth .start ⟨ac, rfl⟩) ⟨bc, rfl⟩)
        (fun path => (Nat.ne_of_lt (f b c bc)) (congrArg date (only path)))
        (fun path => (Nat.ne_of_lt (f a c ac)) (congrArg date (only path)))
  · rintro ⟨outgoing, incoming⟩ C
    let Q := qualified M C
    have later := continuous_forward date Q (fun a b e => f a b e.1)
    have reduce {x y} (eq : component Q x = component Q y) :=
      reduce_walk (C := Q) (fun a b c ab ac => outgoing a b c ab.1 ac.1)
        (fun a b c ac bc => incoming a b c ac.1 bc.1) (walk_iff.mpr eq)
    refine ⟨component Q, ?_, (preserves_iff Q _).mp (component_preserves Q), ?_⟩
    · intro x y same eq
      rcases reduce eq with e | xy | yx
      · exact e
      · exact (Nat.ne_of_lt (later _ _ xy) same).elim
      · exact (Nat.ne_of_lt (later _ _ yx) same.symm).elim
    · intro x y lt eq
      rcases reduce eq with rfl | xy | yx
      · exact (Nat.lt_irrefl _ lt).elim
      · exact xy
      · exact (Nat.lt_asymm lt (later _ _ yx)).elim

end PhilLib.PersonalIdentity.MemoryEvidence
