import PhilLib.Logic.Frames

/-!
# Parts and wholes

Overlap requires a common part. A least element, when present, makes all objects overlap.
We distinguish recovering the relation from identifying objects with the same overlap profile.
-/

namespace PhilLib.Mereology

variable {A : Type} (P : Relation A)

/-- Parthood is a reflexive, transitive and antisymmetric relation. -/
structure Parthood : Prop where
  refl : Frame.Reflexive P
  trans : Frame.Transitive P
  antisymm : ∀ x y, P x y → P y x → x = y

/-- The two objects share a part. -/
def Overlap (x y : A) := ∃ z, P z x ∧ P z y

/-- Failure of parthood has a witness disjoint from the second object. -/
def StrongSupplementation :=
  ∀ x y, ¬ P x y → ∃ z, P z x ∧ ¬ Overlap P z y

/-- A proper part leaves another part of the whole disjoint from it. -/
def WeakSupplementation :=
  ∀ x y, P x y → x ≠ y → ∃ z, P z y ∧ ¬ Overlap P z x

/-- In a partial order, strong supplementation implies weak supplementation. -/
theorem weak_of_strong (h : Parthood P) (s : StrongSupplementation P) :
    WeakSupplementation P :=
  fun x y hp hn => s y x (fun hy => hn (h.antisymm x y hp hy))

/-- Inclusion of full overlap profiles recovers exactly the transitive, strongly
supplemented relations. Reflexivity follows from recovery. Antisymmetry is independent. -/
theorem overlap_recovery_iff :
    (∀ x y, P x y ↔ ∀ z, Overlap P z x → Overlap P z y) ↔
      Frame.Transitive P ∧ StrongSupplementation P := by
  constructor
  · intro cover
    have tr : Frame.Transitive P :=
      fun x y z a b => (cover x z).mpr fun u h =>
        (cover y z).mp b u ((cover x y).mp a u h)
    refine ⟨tr, ?_⟩
    intro x y hn
    apply Classical.byContradiction
    intro no
    apply hn
    apply (cover x y).mpr
    rintro z ⟨u, huz, hux⟩
    have hu : Overlap P u y := Classical.byContradiction fun hd => no ⟨u, hux, hd⟩
    obtain ⟨v, hvu, hvy⟩ := hu
    exact ⟨v, tr v u z hvu huz, hvy⟩
  · rintro ⟨tr, s⟩ x y
    constructor
    · rintro hp z ⟨u, huz, hux⟩
      exact ⟨u, huz, tr u x y hux hp⟩
    · intro cover
      apply Classical.byContradiction
      intro hn
      obtain ⟨z, hz, hd⟩ := s x y hn
      -- A supplement has a part even without a separate reflexivity assumption.
      apply hd
      apply cover z
      by_cases hzz : P z z
      · exact ⟨z, hzz, hz⟩
      · obtain ⟨u, hu, _⟩ := s z z hzz
        exact ⟨u, hu, tr u z x hu hz⟩

/-- For a partial order, strong supplementation is equivalent to recovery by overlap inclusion. -/
theorem strong_iff (h : Parthood P) :
    StrongSupplementation P ↔
      ∀ x y, P x y ↔ ∀ z, Overlap P z x → Overlap P z y :=
  ((overlap_recovery_iff P).trans (and_iff_right h.trans)).symm

/-- In a strongly supplemented partial order, equal overlap profiles imply identity. -/
theorem extensionality (h : Parthood P) (s : StrongSupplementation P)
    {x y : A} (e : ∀ z, Overlap P z x ↔ Overlap P z y) : x = y :=
  h.antisymm x y (((strong_iff P h).mp s x y).mpr fun z => (e z).mp)
    (((strong_iff P h).mp s y x).mpr fun z => (e z).mpr)

/-- The overlap characterization of fusion leaves existence open. -/
def Fusion (F : A → Prop) (x : A) :=
  ∀ z, Overlap P z x ↔ ∃ y, F y ∧ Overlap P z y

/-- In a strongly supplemented partial order, a collection has at most one fusion. -/
theorem fusion_unique (h : Parthood P) (s : StrongSupplementation P)
    {F : A → Prop} {x y : A} (hx : Fusion P F x) (hy : Fusion P F y) : x = y :=
  extensionality P h s fun z => (hx z).trans (hy z).symm

/-- A given fusion is part of exactly the upper bounds of its members.
This uses overlap recovery, with no assumption that other fusions exist. -/
theorem Fusion.part_iff {F : A → Prop} {x : A} (f : Fusion P F x)
    (tr : Frame.Transitive P) (s : StrongSupplementation P) (u : A) :
    P x u ↔ ∀ y, F y → P y u := by
  have recover := (overlap_recovery_iff P).mpr ⟨tr, s⟩
  constructor
  · intro h y hy
    exact (recover y u).mpr fun z hz => (recover x u).mp h z ((f z).mpr ⟨y, hy, hz⟩)
  · intro upper
    apply (recover x u).mpr
    intro z hz
    obtain ⟨y, hy, hzy⟩ := (f z).mp hz
    exact (recover y u).mp (upper y hy) z hzy

/-- Once containment is given, overlap fusion amounts to coverage of
every part of the proposed whole. This direction of comparison needs
neither strong supplementation nor antisymmetry. -/
theorem fusion_iff_covered (refl : Frame.Reflexive P) (tr : Frame.Transitive P)
    {F : A → Prop} {x : A} (upper : ∀ y, F y → P y x) :
    Fusion P F x ↔ ∀ z, P z x → ∃ y, F y ∧ Overlap P z y := by
  constructor
  · exact fun f z hz => (f z).mp ⟨z, refl z, hz⟩
  · intro cover w
    constructor
    · rintro ⟨z, hzw, hzx⟩
      obtain ⟨y, hy, v, hvz, hvy⟩ := cover z hzx
      exact ⟨y, hy, v, tr v z w hvz hzw, hvy⟩
    · rintro ⟨y, hy, z, hzw, hzy⟩
      exact ⟨z, hzw, tr z y x hzy (upper y hy)⟩

/-- Given a least upper bound, a fusion exists exactly when each part
of that bound overlaps a member. Distinct mutual parts are allowed. -/
theorem exists_fusion_iff_covered (tr : Frame.Transitive P) (s : StrongSupplementation P)
    {F : A → Prop} {u : A} (upper : ∀ y, F y → P y u)
    (least : ∀ v, (∀ y, F y → P y v) → P u v) :
    (∃ x, Fusion P F x) ↔ ∀ z, P z u → ∃ y, F y ∧ Overlap P z y := by
  have refl : Frame.Reflexive P := fun z =>
    ((overlap_recovery_iff P).mpr ⟨tr, s⟩ z z).mpr (fun _ h => h)
  constructor
  · rintro ⟨x, f⟩ z hz
    have ux := least x ((Fusion.part_iff P f tr s x).mp (refl x))
    exact (f z).mp ⟨z, refl z, tr z u x hz ux⟩
  · exact fun cover => ⟨u, (fusion_iff_covered P refl tr upper).mpr cover⟩

/-- A two-element chain violates weak supplementation because its least element overlaps everything. -/
theorem order_alone_insufficient :
    ∃ r : Relation Bool, Parthood r ∧ ¬ WeakSupplementation r := by
  let r : Relation Bool := fun x y => x = true → y = true
  have h : Parthood r := by
    refine ⟨fun _ hx => hx, fun _ _ _ f g hx => g (f hx), ?_⟩
    intro x y
    cases x <;> cases y <;> simp [r]
  refine ⟨r, h, ?_⟩
  intro s
  obtain ⟨z, _, hd⟩ := s false true (fun _ => rfl) (by decide)
  exact hd ⟨false, (fun e => by cases e), h.refl false⟩

end PhilLib.Mereology
