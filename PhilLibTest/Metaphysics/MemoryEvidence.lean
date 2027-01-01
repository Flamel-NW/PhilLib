import PhilLib.Metaphysics.MemoryEvidence

/-! Keep the evidence and dates fixed when varying causal eligibility. -/

namespace PhilLibTest.MemoryEvidence
open PhilLib PersonalIdentity FissionScope MemoryEvidence

-- A single eligible branch allows even exact representation. Admitting
-- both competing memories defeats sufficiency on the very same fork.
-- probe: memory_split
example :
    let one := qualified Split.fork (fun _ b => b = some true)
    let both := qualified Split.fork (fun _ _ => True)
    one none (some true) ∧ Exact Split.date (Continuous one) ∧
      ¬ Fits Split.date (Continuous both) := by
  intro one both
  have step : Adjacent Split.date one := by
    rintro _ _ ⟨⟨rfl, _⟩, rfl⟩
    rfl
  refine ⟨⟨⟨rfl, by decide⟩, rfl⟩, (adjacent_exact Split.date ⟨one, step⟩).mp ?_, ?_⟩
  · exact (adjacent_local Split.date ⟨one, step⟩).mpr
      ⟨fun _ _ _ a b => a.2.trans b.2.symm, fun _ _ _ a b => a.1.1.trans b.1.1.symm⟩
  · have eq : both = Split.fork := by
      funext a b
      simp [both, qualified]
    rw [eq]
    rintro ⟨p, s, hp⟩
    exact excludes_fission s hp Split.branches

-- Three successive dates admit all forward arrows. Keeping only the arrows
-- from stage zero preserves sufficiency but loses the forced 1 → 2 link.
-- probe: memory_skipped
example :
    let M : Relation (Fin 3) := fun a b => Skipped.time a < Skipped.time b
    let all := qualified M (fun _ _ => True)
    let first := qualified M (fun a _ => a = 0)
    Exact Skipped.time (Continuous all) ∧ Fits Skipped.time (Continuous first) ∧
      first 0 1 ∧ first 0 2 ∧ ¬ Exact Skipped.time (Continuous first) := by
  intro M all first
  have full : Exact Skipped.time (Continuous all) :=
    ⟨fun _ _ => True, fun _ _ eq _ => Fin.ext eq, fun _ _ _ => rfl,
      fun _ _ lt _ => .direct ⟨lt, trivial⟩⟩
  refine ⟨full, ?_, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ?_⟩
  · obtain ⟨p, s, hp, _⟩ := full
    exact fits_of_refinement (C := fun _ _ => True) (fun _ _ _ _ => trivial) ⟨p, s, hp⟩
  rintro ⟨q, _, h, complete⟩
  have eq := (h 0 1 (.direct ⟨by decide, rfl⟩)).symm.trans (h 0 2 (.direct ⟨by decide, rfl⟩))
  have trans : Frame.Transitive first := by
    exact fun _ _ _ a b => ⟨Nat.lt_trans a.1 b.1, a.2⟩
  have bad := ((direct_iff_transitive first).mpr trans (1, 2)).mpr
    (complete 1 2 (by decide) eq)
  exact (by decide : (1 : Fin 3) ≠ 0) bad.2

-- Distinct dates rule out coeval collisions for every policy. Two memories
-- ending at the last stage violate the incoming condition for exactness.
-- probe: memory_incoming
example :
    let M : Relation (Fin 3) := fun a b => a < b ∧ b = 2
    (∀ C, Fits Skipped.time (Continuous (qualified M C))) ∧
      ¬ (∀ C, Exact Skipped.time (Continuous (qualified M C))) := by
  intro M
  have f : Forward Skipped.time M := fun _ _ e => e.1
  refine ⟨(fits_all_iff Skipped.time M).mpr
    ⟨fun _ _ => True, fun _ _ eq _ => Fin.ext eq, fun _ _ _ => rfl⟩, fun h => ?_⟩
  have incoming := ((exact_all_iff Skipped.time ⟨M, f⟩).mp h).2
  exact (by decide : (0 : Fin 3) ≠ 1) (incoming 0 1 2 ⟨by decide, rfl⟩ ⟨by decide, rfl⟩)

-- Skipping dates is harmless when each stage has at most one candidate on
-- each side. In particular the unrestricted policy admits a two-link chain.
-- probe: memory_every_other
example :
    let M : Relation Nat := fun a b => b = a + 2
    (∀ C, Exact id (Continuous (qualified M C))) ∧ Continuous M 0 4 := by
  intro M
  have f : Forward id M := by
    rintro a _ rfl
    exact Nat.lt_succ_of_lt (Nat.lt_succ_self a)
  exact ⟨(exact_all_iff id ⟨M, f⟩).mpr
    ⟨fun _ _ _ ab ac => ab.trans ac.symm, fun _ _ _ ac bc => Nat.add_right_cancel (ac.symm.trans bc)⟩,
    .extend (.direct (y := 2) rfl) rfl⟩

-- Allowing a self-link breaks necessity. Two targets of the earlier stage
-- coexist with exact representation for every policy on these two dates.
-- probe: memory_loop
example :
    let date : Bool → Nat := fun b => if b then 1 else 0
    let M : Relation Bool := fun a _ => a = false
    M false false ∧ M false true ∧ (∀ C, Exact date (Continuous (qualified M C))) := by
  intro date M
  have single (p : Bool → Bool → Prop) : Single date p := by
    intro x y eq
    cases x <;> cases y <;> simp_all [date]
  refine ⟨rfl, rfl, fun C => ?_⟩
  by_cases e : C false true
  · refine ⟨fun _ _ => True, single _, fun _ _ _ => rfl, ?_⟩
    intro x y lt _
    cases x <;> cases y <;> try contradiction
    exact .direct ⟨rfl, e⟩
  · refine ⟨fun x y => x = y, single _, (preserves_iff _ _).mp ?_, ?_⟩
    · rintro _ y ⟨rfl, hy⟩
      cases y
      · rfl
      · exact (e hy).elim
    · intro a b lt eq
      exact (Nat.ne_of_lt lt (congrArg date ((congrFun eq b).mpr rfl))).elim

end PhilLibTest.MemoryEvidence
