import Mathlib

/-! Fifth cycle I: literal semantic transcription of the actual archived
B and corrected C PROVER9 input files, not of the entire 1991 or 2022
description logic. One ambient domain with Object and Relation1 guards,
relation constants are elements, and equality is system equality.
Source input SHA256 (successful v5 external CI):
B 73d334c3f95b4f2a7eafdf2559652a375ff12200a05324a9eb59c3e0d0b2bd6d
C 3e28ef2d66ab1706746a1735f78e7ae08c761c32fbda3969d08080a396a53570
See https://mally.stanford.edu/cm/ontological-argument/
No distinctness of constants or disjointness of sorts is assumed unless
stated separately. The literal C file has Lemma 2, not connectedness.
Manual transcription, not a certified parser.
-/
namespace OIT.AnselmPublishedInputs

structure Signature (D : Type) where
  obj : D → Prop
  rel1 : D → Prop
  ex1 : D → D → Prop
  ex2 : D → D → D → Prop
  isThe : D → D → Prop
  noneGreater : D
  conceivable : D
  greaterThan : D
  existence : D
  identity : D

variable {D : Type}

def Max (m : Signature D) (x : D) : Prop :=
  m.obj x ∧ m.ex1 m.noneGreater x

def GW (m : Signature D) (x : D) : Prop :=
  ∃ y, m.obj y ∧ m.ex2 m.greaterThan y x ∧ m.ex1 m.conceivable y

def DefMax (m : Signature D) : Prop :=
  ∀ x, m.obj x →
    (m.ex1 m.noneGreater x ↔ m.ex1 m.conceivable x ∧ ¬ GW m x)

def SortNG (m : Signature D) : Prop := m.rel1 m.noneGreater

def P1 (m : Signature D) : Prop := ∃ x, Max m x

def UniqueMax (m : Signature D) (x : D) : Prop :=
  Max m x ∧ ∀ y, Max m y → y = x

def Denotes (m : Signature D) : Prop := ∃ x, UniqueMax m x

def CGoal (m : Signature D) : Prop :=
  ∃ x, m.obj x ∧ m.isThe x m.noneGreater ∧ m.ex1 m.existence x

def CP2 (m : Signature D) : Prop :=
  ¬ CGoal m → ∀ x, (m.obj x ∧ m.isThe x m.noneGreater) → GW m x

def CLemma2 (m : Signature D) : Prop :=
  P1 m → ∃ x, m.obj x ∧ m.ex1 m.noneGreater x ∧
    ∀ y, m.obj y → m.ex1 m.noneGreater y → m.ex2 m.identity y x

def UniqueEx (m : Signature D) : Prop :=
  ∀ x F, (m.obj x ∧ m.rel1 F) →
    (m.isThe x F ↔ m.ex1 F x ∧
      ∀ z, (m.obj z ∧ m.ex1 F z) → m.ex2 m.identity x z)

def Bridge (m : Signature D) : Prop :=
  ∀ x y, (m.obj x ∧ m.obj y) →
    (m.ex2 m.identity x y ↔ x = y)

def CBackground (m : Signature D) : Prop :=
  DefMax m ∧ SortNG m ∧ UniqueEx m ∧ Bridge m

def CTheory (m : Signature D) : Prop :=
  CBackground m ∧ P1 m ∧ CP2 m ∧ CLemma2 m

-- Argument B: actual sorted guards in the archived input.
def BDesc1 (m : Signature D) : Prop :=
  ∀ F, m.rel1 F →
    (∃ y, m.obj y ∧ m.ex1 F y ∧
      ∀ z, m.obj z → m.ex1 F z → z = y) →
    ∃ u, m.obj u ∧ m.isThe u F

def BDesc2 (m : Signature D) : Prop :=
  ∀ F, m.rel1 F → (∃ x, m.obj x ∧ m.isThe x F) →
    ∀ y, m.obj y → m.isThe y F → m.ex1 F y

def BSort (m : Signature D) : Prop :=
  ∀ x F, m.isThe x F → m.rel1 F ∧ m.obj x

def BLemma2 (m : Signature D) : Prop := P1 m → Denotes m

def BP2 (m : Signature D) : Prop :=
  ∀ x, m.obj x →
    (m.isThe x m.noneGreater ∧ ¬ m.ex1 m.existence x) → GW m x

def BName (m : Signature D) (g : D) : Prop := m.isThe g m.noneGreater
def BGoal (m : Signature D) (g : D) : Prop := m.ex1 m.existence g

def BTheory (m : Signature D) (g : D) : Prop :=
  BDesc1 m ∧ BDesc2 m ∧ BSort m ∧ DefMax m ∧
    P1 m ∧ BLemma2 m ∧ BP2 m ∧ BName m g

-- A direct transcription of connectedness from the source webpage.
-- It is NOT a separate assumption in the trimmed C input.
def Connected (m : Signature D) : Prop :=
  ∀ x y, (m.obj x ∧ m.obj y) →
    m.ex2 m.greaterThan x y ∨ m.ex2 m.greaterThan y x ∨ x = y

theorem max_no_gw (m : Signature D) (hd : DefMax m) (x : D)
    (hx : Max m x) : ¬ GW m x :=
  ((hd x hx.1).mp hx.2).2

theorem isThe_exact (m : Signature D) (hs : SortNG m)
    (hu : UniqueEx m) (hb : Bridge m) (x : D) :
    (m.obj x ∧ m.isThe x m.noneGreater) ↔ UniqueMax m x := by
  constructor
  · rintro ⟨ho, hi⟩
    obtain ⟨hm, hall⟩ := (hu x m.noneGreater ⟨ho, hs⟩).mp hi
    refine ⟨⟨ho, hm⟩, ?_⟩
    intro y hy
    exact ((hb x y ⟨ho, hy.1⟩).mp (hall y hy)).symm
  · rintro ⟨hx, hall⟩
    refine ⟨hx.1, (hu x m.noneGreater ⟨hx.1, hs⟩).mpr ⟨hx.2, ?_⟩⟩
    intro y hy
    exact (hb x y ⟨hx.1, hy.1⟩).mpr (hall y hy).symm

theorem c_goal_exact (m : Signature D) (h : CBackground m) :
    CGoal m ↔ ∃ x, UniqueMax m x ∧ m.ex1 m.existence x := by
  constructor
  · rintro ⟨x, ho, hi, he⟩
    exact ⟨x, (isThe_exact m h.2.1 h.2.2.1 h.2.2.2 x).mp ⟨ho, hi⟩, he⟩
  · rintro ⟨x, hx, he⟩
    obtain ⟨ho, hi⟩ := (isThe_exact m h.2.1 h.2.2.1 h.2.2.2 x).mpr hx
    exact ⟨x, ho, hi, he⟩

theorem c_lemma2_exact (m : Signature D) (hb : Bridge m) :
    CLemma2 m ↔ BLemma2 m := by
  constructor
  · intro h hp
    obtain ⟨x, ho, hm, hall⟩ := h hp
    exact ⟨x, ⟨ho, hm⟩, fun y hy =>
      (hb y x ⟨hy.1, ho⟩).mp (hall y hy.1 hy.2)⟩
  · intro h hp
    obtain ⟨x, hx, hall⟩ := h hp
    exact ⟨x, hx.1, hx.2, fun y ho hm =>
      (hb y x ⟨ho, hx.1⟩).mpr (hall y ⟨ho, hm⟩)⟩

theorem c_p2_exact (m : Signature D) (h : CBackground m) :
    CP2 m ↔ (Denotes m → CGoal m) := by
  classical
  constructor
  · intro hw hd
    by_contra hn
    obtain ⟨x, hx⟩ := hd
    have hi := (isThe_exact m h.2.1 h.2.2.1 h.2.2.2 x).mpr hx
    exact max_no_gw m h.1 x hx.1 (hw hn x hi)
  · intro hw hn x hi
    exact False.elim (hn (hw ⟨x,
      (isThe_exact m h.2.1 h.2.2.1 h.2.2.2 x).mp hi⟩))

theorem literal_c_entails (m : Signature D) (h : CTheory m) : CGoal m :=
  (c_p2_exact m h.1).mp h.2.2.1
    ((c_lemma2_exact m h.1.2.2.2).mp h.2.2.2 h.2.1)

theorem connected_implies_lemma2 (m : Signature D)
    (hd : DefMax m) (hc : Connected m) : BLemma2 m := by
  intro hp
  obtain ⟨x, hx⟩ := hp
  refine ⟨x, hx, ?_⟩
  intro y hy
  rcases hc x y ⟨hx.1, hy.1⟩ with hg | hg | he
  · exact False.elim (max_no_gw m hd y hy
      ⟨x, hx.1, hg, ((hd x hx.1).mp hx.2).1⟩)
  · exact False.elim (max_no_gw m hd x hx
      ⟨y, hy.1, hg, ((hd y hy.1).mp hy.2).1⟩)
  · exact he.symm

-- B's named proof does not need BDesc1, P1 or BLemma2.
theorem named_b_entails (m : Signature D) (g : D)
    (h2 : BDesc2 m) (hs : BSort m) (hd : DefMax m)
    (hp : BP2 m) (hn : BName m g) : BGoal m g := by
  classical
  have hsort := hs g m.noneGreater hn
  have hm := h2 m.noneGreater hsort.1 ⟨g, hsort.2, hn⟩ g hsort.2 hn
  by_contra he
  exact max_no_gw m hd g ⟨hsort.2, hm⟩ (hp g hsort.2 ⟨hn, he⟩)

theorem literal_b_entails (m : Signature D) (g : D)
    (h : BTheory m g) : BGoal m g :=
  named_b_entails m g h.2.1 h.2.2.1 h.2.2.2.1
    h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

-- A live literal C model violating connectedness, so substituting
-- connectedness for Lemma 2 is a genuine strengthening of model classes.
-- Constant co-denotation is intentional: the original file permits it.
def disconnectedC : Signature Bool where
  obj := fun _ => True
  rel1 := fun _ => True
  ex1 := fun _ x => x = false
  ex2 := fun r x y => r = true ∧ x = y
  isThe := fun x _ => x = false
  noneGreater := false
  conceivable := true
  greaterThan := false
  existence := false
  identity := true

theorem disconnected_c_background : CBackground disconnectedC := by
  refine ⟨?_, trivial, ?_, ?_⟩
  · intro x _
    simp [DefMax, disconnectedC, GW]
  · intro x F _
    change x = false ↔ x = false ∧ ∀ z : Bool, (True ∧ z = false) → true = true ∧ x = z
    constructor
    · intro hx
      refine ⟨hx, ?_⟩
      intro z hz
      exact ⟨rfl, hx.trans hz.2.symm⟩
    · exact fun h => h.1
  · intro x y _
    simp [disconnectedC]

theorem disconnected_c_goal : CGoal disconnectedC :=
  ⟨false, trivial, rfl, rfl⟩

theorem disconnected_c_theory : CTheory disconnectedC := by
  refine ⟨disconnected_c_background, ⟨false, trivial, rfl⟩, ?_, ?_⟩
  · intro hn
    exact False.elim (hn disconnected_c_goal)
  · intro _
    refine ⟨false, trivial, rfl, ?_⟩
    intro y _ hy
    exact ⟨rfl, hy⟩

theorem disconnected_c_not_connected : ¬ Connected disconnectedC := by
  intro h
  have hf := h false true ⟨trivial, trivial⟩
  simpa [disconnectedC] using hf

theorem literal_c_strictly_weaker_than_connected_replacement :
    (∃ m : Signature Bool, CTheory m ∧ ¬ Connected m) :=
  ⟨disconnectedC, disconnected_c_theory, disconnected_c_not_connected⟩

end OIT.AnselmPublishedInputs

#print axioms OIT.AnselmPublishedInputs.max_no_gw
#print axioms OIT.AnselmPublishedInputs.isThe_exact
#print axioms OIT.AnselmPublishedInputs.c_goal_exact
#print axioms OIT.AnselmPublishedInputs.c_lemma2_exact
#print axioms OIT.AnselmPublishedInputs.c_p2_exact
#print axioms OIT.AnselmPublishedInputs.literal_c_entails
#print axioms OIT.AnselmPublishedInputs.connected_implies_lemma2
#print axioms OIT.AnselmPublishedInputs.named_b_entails
#print axioms OIT.AnselmPublishedInputs.literal_b_entails
#print axioms OIT.AnselmPublishedInputs.disconnected_c_background
#print axioms OIT.AnselmPublishedInputs.disconnected_c_goal
#print axioms OIT.AnselmPublishedInputs.disconnected_c_theory
#print axioms OIT.AnselmPublishedInputs.disconnected_c_not_connected
#print axioms OIT.AnselmPublishedInputs.literal_c_strictly_weaker_than_connected_replacement


/-! Fifth-cycle common-target comparison. Forget only Is_the and B's
extra name g, keeping the same ambient domain, Object, Relation1,
Ex1, Ex2 and the five constants. This is a projection of the manually
transcribed source inputs, not the full philosophical theories.
-/
namespace OIT.AnselmPublishedInputs

def CommonGoal (m : Signature D) : Prop :=
  ∃ x, UniqueMax m x ∧ m.ex1 m.existence x

def SharedCore (m : Signature D) : Prop :=
  DefMax m ∧ SortNG m ∧ CommonGoal m

def BAlignment (m : Signature D) (g : D) : Prop :=
  BDesc2 m ∧ BSort m ∧ P1 m ∧ BLemma2 m ∧ BName m g

theorem aligned_name_unique (m : Signature D) (g : D)
    (h : BAlignment m g) : UniqueMax m g := by
  have hs := h.2.1 g m.noneGreater h.2.2.2.2
  have hg : Max m g :=
    ⟨hs.2, h.1 m.noneGreater hs.1
      ⟨g, hs.2, h.2.2.2.2⟩ g hs.2 h.2.2.2.2⟩
  obtain ⟨x, hx, hu⟩ := h.2.2.2.1 h.2.2.1
  exact ⟨hg, fun y hy => (hu y hy).trans (hu g hg).symm⟩

theorem b_goal_aligned (m : Signature D) (g : D)
    (h : BAlignment m g) : BGoal m g ↔ CommonGoal m := by
  have hg := aligned_name_unique m g h
  constructor
  · intro he
    exact ⟨g, hg, he⟩
  · rintro ⟨x, hx, he⟩
    have eq : x = g := hg.2 x hx.1
    subst x
    exact he

theorem b_c_goal_aligned (m : Signature D) (g : D)
    (h : BAlignment m g) : BGoal m g ↔ CGoal m := by
  have hg := aligned_name_unique m g h
  constructor
  · intro he
    exact ⟨g, hg.1.1, h.2.2.2.2, he⟩
  · rintro ⟨x, ho, hi, he⟩
    have hs := h.2.1 x m.noneGreater hi
    have hx : Max m x :=
      ⟨ho, h.1 m.noneGreater hs.1 ⟨x, ho, hi⟩ x ho hi⟩
    have eq := hg.2 x hx
    subst x
    exact he

theorem b_shared_core (m : Signature D) (g : D)
    (h : BTheory m g) : SharedCore m := by
  have hn : BName m g := h.2.2.2.2.2.2.2
  refine ⟨h.2.2.2.1, (h.2.2.1 g m.noneGreater hn).1, ?_⟩
  apply (b_goal_aligned m g
    ⟨h.2.1, h.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, hn⟩).mp
  exact literal_b_entails m g h

theorem c_shared_core (m : Signature D) (h : CTheory m) :
    SharedCore m :=
  ⟨h.1.1, h.1.2.1, (c_goal_exact m h.1).mp (literal_c_entails m h)⟩

def WithDescription (m : Signature D) (d : D → D → Prop) : Signature D :=
  {m with isThe := d}

def CanonicalDescription (m : Signature D) (x F : D) : Prop :=
  m.obj x ∧ m.rel1 F ∧ m.ex1 F x ∧
    ∀ z, m.obj z → m.ex1 F z → z = x

def Normalized (m : Signature D) : Signature D :=
  WithDescription m (CanonicalDescription m)

theorem normalized_desc1 (m : Signature D) : BDesc1 (Normalized m) := by
  intro F hf h
  obtain ⟨x, ho, he, hu⟩ := h
  exact ⟨x, ho, ho, hf, he, hu⟩

theorem normalized_desc2 (m : Signature D) : BDesc2 (Normalized m) := by
  intro F _ _ y _ hy
  exact hy.2.2.1

theorem normalized_sort (m : Signature D) : BSort (Normalized m) := by
  intro x F h
  exact ⟨h.2.1, h.1⟩

theorem core_build_b (m : Signature D) (h : SharedCore m) :
    ∃ g, BTheory (Normalized m) g := by
  obtain ⟨hd, hs, x, hx, he⟩ := h
  refine ⟨x, normalized_desc1 m, normalized_desc2 m, normalized_sort m,
    hd, ⟨x, hx.1⟩, (fun _ => ⟨x, hx⟩), ?_, ?_⟩
  · intro y _ hy
    have hm : Max m y := ⟨hy.1.1, hy.1.2.2.1⟩
    have eq := hx.2 y hm
    subst y
    exact False.elim (hy.2 he)
  · exact ⟨hx.1.1, hs, hx.1.2, fun z ho hz => hx.2 z ⟨ho, hz⟩⟩

theorem normalized_unique_ex (m : Signature D) (hb : Bridge m) :
    UniqueEx (Normalized m) := by
  intro x F h
  constructor
  · intro hi
    refine ⟨hi.2.2.1, ?_⟩
    intro z hz
    exact (hb x z ⟨h.1, hz.1⟩).mpr (hi.2.2.2 z hz.1 hz.2).symm
  · rintro ⟨he, hu⟩
    refine ⟨h.1, h.2, he, ?_⟩
    intro z ho hz
    exact ((hb x z ⟨h.1, ho⟩).mp (hu z ⟨ho, hz⟩)).symm

theorem core_build_c (m : Signature D) (h : SharedCore m) (hb : Bridge m) :
    CTheory (Normalized m) := by
  obtain ⟨hd, hs, x, hx, he⟩ := h
  have bg : CBackground (Normalized m) :=
    ⟨hd, hs, normalized_unique_ex m hb, hb⟩
  have goal : CGoal (Normalized m) :=
    (c_goal_exact (Normalized m) bg).mpr ⟨x, hx, he⟩
  refine ⟨bg, ⟨x, hx.1⟩, ?_, ?_⟩
  · intro hn
    exact False.elim (hn goal)
  · exact (c_lemma2_exact (Normalized m) hb).mpr (fun _ => ⟨x, hx⟩)

-- Exact existential projection: no new semantic constraints are hidden
-- in the auxiliary description predicate or B's extra name.
theorem b_projection_exact (m : Signature D) :
    (∃ d : D → D → Prop, ∃ g, BTheory (WithDescription m d) g) ↔
    SharedCore m := by
  constructor
  · rintro ⟨d, g, h⟩
    exact b_shared_core (WithDescription m d) g h
  · intro h
    obtain ⟨g, hg⟩ := core_build_b m h
    exact ⟨CanonicalDescription m, g, hg⟩

theorem c_projection_exact (m : Signature D) :
    (∃ d : D → D → Prop, CTheory (WithDescription m d)) ↔
    SharedCore m ∧ Bridge m := by
  constructor
  · rintro ⟨d, h⟩
    exact ⟨c_shared_core (WithDescription m d) h, h.1.2.2.2⟩
  · rintro ⟨h, hb⟩
    exact ⟨CanonicalDescription m, core_build_c m h hb⟩

theorem projections_agree_with_bridge (m : Signature D) (hb : Bridge m) :
    (∃ d : D → D → Prop, ∃ g, BTheory (WithDescription m d) g) ↔
    (∃ d : D → D → Prop, CTheory (WithDescription m d)) := by
  rw [b_projection_exact, c_projection_exact]
  exact ⟨fun h => ⟨h, hb⟩, fun h => h.1⟩

-- B does not constrain Ex2(identity,...); C does. This difference
-- survives eliminating Is_the and g if that relation is retained.
def Unbridged : Signature Bool :=
  {disconnectedC with ex2 := fun _ _ _ => False}

theorem unbridged_core : SharedCore Unbridged := by
  refine ⟨?_, trivial, ?_⟩
  · intro x _
    simp [Unbridged, disconnectedC, GW]
  · exact ⟨false, ⟨⟨trivial, rfl⟩, fun _ hy => hy.2⟩, rfl⟩

theorem unbridged_not_bridge : ¬ Bridge Unbridged := by
  intro h
  exact (h false false ⟨trivial, trivial⟩).mpr rfl

theorem strict_projection_gap :
    (∃ d : Bool → Bool → Prop, ∃ g, BTheory (WithDescription Unbridged d) g) ∧
    ¬ (∃ d : Bool → Bool → Prop, CTheory (WithDescription Unbridged d)) := by
  exact ⟨(b_projection_exact Unbridged).mpr unbridged_core,
    fun h => unbridged_not_bridge ((c_projection_exact Unbridged).mp h).2⟩

end OIT.AnselmPublishedInputs

#print axioms OIT.AnselmPublishedInputs.aligned_name_unique
#print axioms OIT.AnselmPublishedInputs.b_goal_aligned
#print axioms OIT.AnselmPublishedInputs.b_c_goal_aligned
#print axioms OIT.AnselmPublishedInputs.b_shared_core
#print axioms OIT.AnselmPublishedInputs.c_shared_core
#print axioms OIT.AnselmPublishedInputs.normalized_desc1
#print axioms OIT.AnselmPublishedInputs.normalized_desc2
#print axioms OIT.AnselmPublishedInputs.normalized_sort
#print axioms OIT.AnselmPublishedInputs.core_build_b
#print axioms OIT.AnselmPublishedInputs.normalized_unique_ex
#print axioms OIT.AnselmPublishedInputs.core_build_c
#print axioms OIT.AnselmPublishedInputs.b_projection_exact
#print axioms OIT.AnselmPublishedInputs.c_projection_exact
#print axioms OIT.AnselmPublishedInputs.projections_agree_with_bridge
#print axioms OIT.AnselmPublishedInputs.unbridged_core
#print axioms OIT.AnselmPublishedInputs.unbridged_not_bridge
#print axioms OIT.AnselmPublishedInputs.strict_projection_gap


/-! Identity-slice completion. This distinguishes a representational
difference from a constraint that survives forgetting the interpretation
of identity. Relation constants, domain, and all other slices are fixed.
If identity and greaterThan co-denote, changing the identity slice also
changes greaterThan; this is not silently ruled out.
-/
namespace OIT.AnselmPublishedInputs

noncomputable def WithIdentitySlice (m : Signature D) (R : D → D → Prop) :
    Signature D := by
  classical
  exact {m with ex2 := fun r x y =>
    if r = m.identity then R x y else m.ex2 r x y}

theorem identity_separated (m : Signature D) (h : SharedCore m)
    (hb : Bridge m) : m.identity ≠ m.greaterThan := by
  intro he
  obtain ⟨hd, _, x, hx, _⟩ := h
  have hr : m.ex2 m.greaterThan x x := by
    rw [← he]
    exact (hb x x ⟨hx.1.1, hx.1.1⟩).mpr rfl
  exact max_no_gw m hd x hx.1
    ⟨x, hx.1.1, hr, ((hd x hx.1.1).mp hx.1.2).1⟩

theorem slice_core_iff (m : Signature D) (R : D → D → Prop)
    (h : m.identity ≠ m.greaterThan) :
    SharedCore (WithIdentitySlice m R) ↔ SharedCore m := by
  classical
  simp [SharedCore, DefMax, GW, CommonGoal, UniqueMax, Max, SortNG,
    WithIdentitySlice, Ne.symm h]

theorem equality_slice_bridge (m : Signature D) :
    Bridge (WithIdentitySlice m (fun x y => x = y)) := by
  classical
  intro x y _
  simp [WithIdentitySlice]

theorem c_identity_completion_exact (m : Signature D) :
    (∃ R d : D → D → Prop,
      CTheory (WithDescription (WithIdentitySlice m R) d)) ↔
    SharedCore m ∧ m.identity ≠ m.greaterThan := by
  constructor
  · rintro ⟨R, d, h⟩
    have hc := (c_projection_exact (WithIdentitySlice m R)).mp ⟨d, h⟩
    have hn : m.identity ≠ m.greaterThan :=
      identity_separated (WithIdentitySlice m R) hc.1 hc.2
    exact ⟨(slice_core_iff m R hn).mp hc.1, hn⟩
  · rintro ⟨hc, hn⟩
    let n := WithIdentitySlice m (fun x y => x = y)
    have hcore : SharedCore n :=
      (slice_core_iff m (fun x y => x = y) hn).mpr hc
    have hb : Bridge n := equality_slice_bridge m
    exact ⟨(fun x y => x = y), CanonicalDescription n,
      core_build_c n hcore hb⟩

theorem b_c_completion_agree (m : Signature D)
    (h : m.identity ≠ m.greaterThan) :
    (∃ d : D → D → Prop, ∃ g, BTheory (WithDescription m d) g) ↔
    (∃ R d : D → D → Prop,
      CTheory (WithDescription (WithIdentitySlice m R) d)) := by
  rw [b_projection_exact, c_identity_completion_exact]
  exact ⟨fun hc => ⟨hc, h⟩, fun hc => hc.1⟩

def AliasedIdentity : Signature Bool :=
  {disconnectedC with identity := disconnectedC.greaterThan}

theorem aliased_core : SharedCore AliasedIdentity :=
  c_shared_core disconnectedC disconnected_c_theory

theorem aliased_b_no_c_completion :
    (∃ d : Bool → Bool → Prop, ∃ g,
      BTheory (WithDescription AliasedIdentity d) g) ∧
    ¬ (∃ R d : Bool → Bool → Prop,
      CTheory (WithDescription (WithIdentitySlice AliasedIdentity R) d)) := by
  refine ⟨(b_projection_exact AliasedIdentity).mpr aliased_core, ?_⟩
  intro h
  exact ((c_identity_completion_exact AliasedIdentity).mp h).2 rfl

end OIT.AnselmPublishedInputs

#print axioms OIT.AnselmPublishedInputs.identity_separated
#print axioms OIT.AnselmPublishedInputs.slice_core_iff
#print axioms OIT.AnselmPublishedInputs.equality_slice_bridge
#print axioms OIT.AnselmPublishedInputs.c_identity_completion_exact
#print axioms OIT.AnselmPublishedInputs.b_c_completion_agree
#print axioms OIT.AnselmPublishedInputs.aliased_core
#print axioms OIT.AnselmPublishedInputs.aliased_b_no_c_completion


/-! Fresh auxiliary identity. Keep all old elements embedded, all old
Object/Relation1 truth values and all old Ex1/Ex2 tuples. Change the
interpretation of the identity CONSTANT to the fresh non-object element,
and permit a new Is_the interpretation. This is not a model extension
in the full original signature, nor a claim about the full historical
description logic. It is a controlled change of auxiliary vocabulary
with exact preservation of the object fragment.
-/
namespace OIT.AnselmPublishedInputs

def FreshLift (m : Signature D) : Signature (Option D) where
  obj := fun
    | none => False
    | some x => m.obj x
  rel1 := fun
    | none => False
    | some r => m.rel1 r
  ex1 := fun r x =>
    match r, x with
    | some a, some b => m.ex1 a b
    | _, _ => False
  ex2 := fun r x y =>
    match r, x, y with
    | none, a, b => a = b
    | some a, some b, some c => m.ex2 a b c
    | _, _, _ => False
  isThe := fun r x =>
    match r, x with
    | some a, some b => m.isThe a b
    | _, _ => False
  noneGreater := some m.noneGreater
  conceivable := some m.conceivable
  greaterThan := some m.greaterThan
  existence := some m.existence
  identity := none

theorem fresh_not_object (m : Signature D) :
    ¬ (FreshLift m).obj none := fun h => h

theorem fresh_preserves_old (m : Signature D) :
    (∀ x, (FreshLift m).obj (some x) ↔ m.obj x) ∧
    (∀ r, (FreshLift m).rel1 (some r) ↔ m.rel1 r) ∧
    (∀ r x, (FreshLift m).ex1 (some r) (some x) ↔ m.ex1 r x) ∧
    (∀ r x y, (FreshLift m).ex2 (some r) (some x) (some y) ↔
      m.ex2 r x y) := by
  exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

def freshObjectEquiv (m : Signature D) :
    {x : D // m.obj x} ≃ {x : Option D // (FreshLift m).obj x} where
  toFun x := ⟨some x.1, x.2⟩
  invFun x := match x with
    | ⟨none, h⟩ => False.elim h
    | ⟨some y, h⟩ => ⟨y, h⟩
  left_inv := by
    rintro ⟨x, hx⟩
    rfl
  right_inv := by
    rintro ⟨x, hx⟩
    cases x with
    | none => exact False.elim hx
    | some x => rfl

theorem fresh_gw_some (m : Signature D) (x : D) :
    GW (FreshLift m) (some x) ↔ GW m x := by
  constructor
  · rintro ⟨y, ho, hg, hc⟩
    cases y with
    | none => exact False.elim ho
    | some y => exact ⟨y, ho, hg, hc⟩
  · rintro ⟨y, ho, hg, hc⟩
    exact ⟨some y, ho, hg, hc⟩

theorem fresh_defmax_iff (m : Signature D) :
    DefMax (FreshLift m) ↔ DefMax m := by
  constructor
  · intro h x hx
    have h' := h (some x) hx
    change (m.ex1 m.noneGreater x ↔
      m.ex1 m.conceivable x ∧ ¬ GW (FreshLift m) (some x)) at h'
    rw [fresh_gw_some] at h'
    exact h'
  · intro h x hx
    cases x with
    | none => exact False.elim hx
    | some x =>
      change m.ex1 m.noneGreater x ↔
        m.ex1 m.conceivable x ∧ ¬ GW (FreshLift m) (some x)
      rw [fresh_gw_some]
      exact h x hx

theorem fresh_unique_some (m : Signature D) (x : D) :
    UniqueMax (FreshLift m) (some x) ↔ UniqueMax m x := by
  constructor
  · rintro ⟨hx, hu⟩
    refine ⟨hx, ?_⟩
    intro y hy
    exact Option.some.inj (hu (some y) hy)
  · rintro ⟨hx, hu⟩
    refine ⟨hx, ?_⟩
    intro y hy
    cases y with
    | none => exact False.elim hy.1
    | some y => exact congrArg some (hu y hy)

theorem fresh_common_goal_iff (m : Signature D) :
    CommonGoal (FreshLift m) ↔ CommonGoal m := by
  constructor
  · rintro ⟨x, hx, he⟩
    cases x with
    | none => exact False.elim hx.1.1
    | some x =>
      exact ⟨x, (fresh_unique_some m x).mp hx, he⟩
  · rintro ⟨x, hx, he⟩
    exact ⟨some x, (fresh_unique_some m x).mpr hx, he⟩

theorem fresh_core_iff (m : Signature D) :
    SharedCore (FreshLift m) ↔ SharedCore m := by
  constructor
  · intro h
    exact ⟨(fresh_defmax_iff m).mp h.1, h.2.1,
      (fresh_common_goal_iff m).mp h.2.2⟩
  · intro h
    exact ⟨(fresh_defmax_iff m).mpr h.1, h.2.1,
      (fresh_common_goal_iff m).mpr h.2.2⟩

theorem fresh_bridge (m : Signature D) : Bridge (FreshLift m) := by
  intro x y _
  exact Iff.rfl

theorem fresh_c_projection_exact (m : Signature D) :
    (∃ d : Option D → Option D → Prop,
      CTheory (WithDescription (FreshLift m) d)) ↔ SharedCore m := by
  rw [c_projection_exact, fresh_core_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, fresh_bridge m⟩⟩

-- Main negative novelty diagnostic: the B/C projection gap vanishes
-- if a fresh non-object relation code and description completion are
-- allowed. This does NOT preserve sentences referring to the old
-- denotation of identity or to the size of the entire ambient domain.
theorem b_iff_fresh_c (m : Signature D) :
    (∃ d : D → D → Prop, ∃ g, BTheory (WithDescription m d) g) ↔
    (∃ d : Option D → Option D → Prop,
      CTheory (WithDescription (FreshLift m) d)) := by
  rw [b_projection_exact, fresh_c_projection_exact]

theorem aliased_has_fresh_c :
    (¬ ∃ R d : Bool → Bool → Prop,
      CTheory (WithDescription (WithIdentitySlice AliasedIdentity R) d)) ∧
    (∃ d : Option Bool → Option Bool → Prop,
      CTheory (WithDescription (FreshLift AliasedIdentity) d)) := by
  exact ⟨aliased_b_no_c_completion.2,
    (b_iff_fresh_c AliasedIdentity).mp aliased_b_no_c_completion.1⟩

end OIT.AnselmPublishedInputs

#print axioms OIT.AnselmPublishedInputs.fresh_not_object
#print axioms OIT.AnselmPublishedInputs.fresh_preserves_old
#print axioms OIT.AnselmPublishedInputs.freshObjectEquiv
#print axioms OIT.AnselmPublishedInputs.fresh_gw_some
#print axioms OIT.AnselmPublishedInputs.fresh_defmax_iff
#print axioms OIT.AnselmPublishedInputs.fresh_unique_some
#print axioms OIT.AnselmPublishedInputs.fresh_common_goal_iff
#print axioms OIT.AnselmPublishedInputs.fresh_core_iff
#print axioms OIT.AnselmPublishedInputs.fresh_bridge
#print axioms OIT.AnselmPublishedInputs.fresh_c_projection_exact
#print axioms OIT.AnselmPublishedInputs.b_iff_fresh_c
#print axioms OIT.AnselmPublishedInputs.aliased_has_fresh_c


/-! All-formula object-fragment consequence equivalence.
The language has equality, conceivable, maximal, real existence and
greater-than, with quantifiers ranging ONLY over Object. Variables are
natural numbers; updating an assignment implements lexical binding.
No relation-code quantifiers, ambient cardinality assertions, Is_the
or identity-constant assertions are expressible here.
This is a restricted consequence-equivalence result, not full Morita
or definitional equivalence of the published theories.
-/
namespace OIT.AnselmPublishedInputs

inductive ObjectFormula where
  | eq : Nat → Nat → ObjectFormula
  | conceivable : Nat → ObjectFormula
  | maximal : Nat → ObjectFormula
  | realExists : Nat → ObjectFormula
  | greater : Nat → Nat → ObjectFormula
  | neg : ObjectFormula → ObjectFormula
  | conj : ObjectFormula → ObjectFormula → ObjectFormula
  | all : Nat → ObjectFormula → ObjectFormula

abbrev Obj (m : Signature D) := {x : D // m.obj x}

def objRealize (m : Signature D) (e : Nat → Obj m) :
    ObjectFormula → Prop
  | .eq i j => (e i).1 = (e j).1
  | .conceivable i => m.ex1 m.conceivable (e i).1
  | .maximal i => m.ex1 m.noneGreater (e i).1
  | .realExists i => m.ex1 m.existence (e i).1
  | .greater i j => m.ex2 m.greaterThan (e i).1 (e j).1
  | .neg p => ¬ objRealize m e p
  | .conj p q => objRealize m e p ∧ objRealize m e q
  | .all i p => ∀ x : Obj m, objRealize m (Function.update e i x) p

theorem update_fresh_commutes (m : Signature D) (e : Nat → Obj m)
    (i : Nat) (x : Obj m) :
    (fun j => freshObjectEquiv m (Function.update e i x j)) =
      Function.update (fun j => freshObjectEquiv m (e j)) i
        (freshObjectEquiv m x) := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update, h]

theorem objRealize_fresh (m : Signature D) (f : ObjectFormula)
    (e : Nat → Obj m) :
    objRealize (FreshLift m) (fun j => freshObjectEquiv m (e j)) f ↔
      objRealize m e f := by
  induction f generalizing e with
  | eq i j =>
      change (some (e i).1 = some (e j).1) ↔ (e i).1 = (e j).1
      exact ⟨Option.some.inj, congrArg some⟩
  | conceivable i => exact Iff.rfl
  | maximal i => exact Iff.rfl
  | realExists i => exact Iff.rfl
  | greater i j => exact Iff.rfl
  | neg p ih =>
      exact not_congr (ih e)
  | conj p q ihp ihq =>
      exact and_congr (ihp e) (ihq e)
  | all i p ih =>
      constructor
      · intro h x
        have hx := h (freshObjectEquiv m x)
        apply (ih (Function.update e i x)).mp
        rw [update_fresh_commutes]
        exact hx
      · intro h y
        obtain ⟨x, rfl⟩ := (freshObjectEquiv m).surjective y
        have hx := (ih (Function.update e i x)).mpr (h x)
        rw [update_fresh_commutes] at hx
        exact hx

theorem objRealize_description_irrelevant (m : Signature D)
    (d : D → D → Prop) (f : ObjectFormula) (e : Nat → Obj m) :
    objRealize (WithDescription m d) e f ↔ objRealize m e f := by
  induction f generalizing e with
  | eq i j => exact Iff.rfl
  | conceivable i => exact Iff.rfl
  | maximal i => exact Iff.rfl
  | realExists i => exact Iff.rfl
  | greater i j => exact Iff.rfl
  | neg p ih => exact not_congr (ih e)
  | conj p q ihp ihq => exact and_congr (ihp e) (ihq e)
  | all i p ih =>
      exact ⟨fun h x => (ih (Function.update e i x)).mp (h x),
        fun h x => (ih (Function.update e i x)).mpr (h x)⟩

def BObjEntails (f : ObjectFormula) : Prop :=
  ∀ (A : Type) (m : Signature A) (g : A), BTheory m g →
    ∀ e : Nat → Obj m, objRealize m e f

def CObjEntails (f : ObjectFormula) : Prop :=
  ∀ (A : Type) (m : Signature A), CTheory m →
    ∀ e : Nat → Obj m, objRealize m e f

theorem b_c_all_object_consequences (f : ObjectFormula) :
    BObjEntails f ↔ CObjEntails f := by
  constructor
  · intro h A m hc e
    obtain ⟨g, hg⟩ := core_build_b m (c_shared_core m hc)
    have hf := h A (Normalized m) g hg e
    exact (objRealize_description_irrelevant m (CanonicalDescription m) f e).mp hf
  · intro h A m g hb e
    have hk := (fresh_core_iff m).mpr (b_shared_core m g hb)
    have hc := core_build_c (FreshLift m) hk (fresh_bridge m)
    let en : Nat → Obj (FreshLift m) := fun j => freshObjectEquiv m (e j)
    have hf := h (Option A) (Normalized (FreshLift m)) hc en
    have hf' := (objRealize_description_irrelevant (FreshLift m)
      (CanonicalDescription (FreshLift m)) f en).mp hf
    exact (objRealize_fresh m f e).mp hf'

end OIT.AnselmPublishedInputs

#print axioms OIT.AnselmPublishedInputs.update_fresh_commutes
#print axioms OIT.AnselmPublishedInputs.objRealize_fresh
#print axioms OIT.AnselmPublishedInputs.objRealize_description_irrelevant
#print axioms OIT.AnselmPublishedInputs.b_c_all_object_consequences


/-! Source-premise ablation on an aligned target.
The two deletion operations below are syntactic deletions of assumptions
from the manually transcribed source B and C, NOT claims about which
premises are independently justified by the historical author.
Exact existential projections forget the description predicate and,
where present, the extra name. The identity bridge is retained in C.
-/
namespace OIT.AnselmPublishedInputs

def BNoName (m : Signature D) : Prop :=
  BDesc1 m ∧ BDesc2 m ∧ BSort m ∧ DefMax m ∧
    P1 m ∧ BLemma2 m ∧ BP2 m

def BNoP2 (m : Signature D) (g : D) : Prop :=
  BDesc1 m ∧ BDesc2 m ∧ BSort m ∧ DefMax m ∧
    P1 m ∧ BLemma2 m ∧ BName m g

def CNoP2 (m : Signature D) : Prop :=
  CBackground m ∧ P1 m ∧ CLemma2 m

def StructuralCore (m : Signature D) : Prop :=
  DefMax m ∧ SortNG m ∧ Denotes m

theorem b_no_name_denotes (m : Signature D) (h : BNoName m) :
    Denotes m := h.2.2.2.2.2.1 h.2.2.2.2.1

theorem b_no_name_sort_entails (m : Signature D)
    (h : BNoName m) (hs : SortNG m) : CommonGoal m := by
  obtain ⟨x, hx, hu⟩ := b_no_name_denotes m h
  obtain ⟨g, ho, hi⟩ := h.1 m.noneGreater hs
    ⟨x, hx.1, hx.2, fun y hy hm => hu y ⟨hy, hm⟩⟩
  have hm : Max m g :=
    ⟨ho, h.2.1 m.noneGreater hs ⟨g, ho, hi⟩ g ho hi⟩
  have he : BGoal m g := named_b_entails m g h.2.1 h.2.2.1
    h.2.2.2.1 h.2.2.2.2.2.2 hi
  exact ⟨g, ⟨hm, fun y hy => (hu y hy).trans (hu g hm).symm⟩, he⟩

theorem b_no_name_projection_exact (m : Signature D) :
    (∃ d : D → D → Prop, BNoName (WithDescription m d)) ↔
    (DefMax m ∧ Denotes m ∧ (SortNG m → CommonGoal m)) := by
  constructor
  · rintro ⟨d, h⟩
    exact ⟨h.2.2.2.1, b_no_name_denotes (WithDescription m d) h,
      b_no_name_sort_entails (WithDescription m d) h⟩
  · rintro ⟨hd, ⟨x, hx, hu⟩, hcond⟩
    refine ⟨CanonicalDescription m, normalized_desc1 m,
      normalized_desc2 m, normalized_sort m, hd,
      ⟨x, hx⟩, (fun _ => ⟨x, hx, hu⟩), ?_⟩
    intro y _ hy
    have hs : SortNG m := hy.1.2.1
    obtain ⟨z, hz, he⟩ := hcond hs
    have hm : Max m y := ⟨hy.1.1, hy.1.2.2.1⟩
    have eq := hz.2 y hm
    subst y
    exact False.elim (hy.2 he)

theorem b_no_p2_projection_exact (m : Signature D) :
    (∃ d : D → D → Prop, ∃ g, BNoP2 (WithDescription m d) g) ↔
    StructuralCore m := by
  constructor
  · rintro ⟨d, g, h⟩
    have hs := h.2.2.1 g m.noneGreater h.2.2.2.2.2.2
    exact ⟨h.2.2.2.1, hs.1, h.2.2.2.2.2.1 h.2.2.2.2.1⟩
  · rintro ⟨hd, hs, x, hx, hu⟩
    exact ⟨CanonicalDescription m, x, normalized_desc1 m,
      normalized_desc2 m, normalized_sort m, hd, ⟨x, hx⟩,
      (fun _ => ⟨x, hx, hu⟩),
      ⟨hx.1, hs, hx.2, fun y ho he => hu y ⟨ho, he⟩⟩⟩

theorem c_no_p2_projection_exact (m : Signature D) :
    (∃ d : D → D → Prop, CNoP2 (WithDescription m d)) ↔
    StructuralCore m ∧ Bridge m := by
  constructor
  · rintro ⟨d, h⟩
    exact ⟨⟨h.1.1, h.1.2.1,
      (c_lemma2_exact (WithDescription m d) h.1.2.2.2).mp
        h.2.2 h.2.1⟩, h.1.2.2.2⟩
  · rintro ⟨⟨hd, hs, x, hx⟩, hb⟩
    exact ⟨CanonicalDescription m,
      ⟨hd, hs, normalized_unique_ex m hb, hb⟩,
      ⟨x, hx.1⟩, (c_lemma2_exact (Normalized m) hb).mpr
        (fun _ => ⟨x, hx⟩)⟩

theorem b_p2_exact_on_structure (m : Signature D) (g : D)
    (h : BNoP2 m g) : BP2 m ↔ CommonGoal m := by
  have ha : BAlignment m g :=
    ⟨h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2⟩
  have hg := aligned_name_unique m g ha
  constructor
  · intro hp
    exact (b_goal_aligned m g ha).mp
      (named_b_entails m g h.2.1 h.2.2.1 h.2.2.2.1 hp ha.2.2.2.2)
  · rintro ⟨x, hx, he⟩ y ho hy
    have hs := h.2.2.1 y m.noneGreater hy.1
    have hm : Max m y :=
      ⟨ho, h.2.1 m.noneGreater hs.1 ⟨y, ho, hy.1⟩ y ho hy.1⟩
    have eq : y = x := hx.2 y hm
    subst y
    exact False.elim (hy.2 he)

theorem c_p2_exact_on_structure (m : Signature D) (h : CNoP2 m) :
    CP2 m ↔ CommonGoal m := by
  have hd : Denotes m :=
    (c_lemma2_exact m h.1.2.2.2).mp h.2.2 h.2.1
  exact ⟨fun hp => (c_goal_exact m h.1).mp ((c_p2_exact m h.1).mp hp hd),
    fun hq => (c_p2_exact m h.1).mpr (fun _ => (c_goal_exact m h.1).mpr hq)⟩

-- Two concrete models with identical object/greater/conceivable/maximal
-- data but opposite real-existence polarity. Use distinct relation codes
-- for maximal and existence; no assumption of code distinctness globally.
def PolarityModel (p sorted : Bool) : Signature (Fin 3) where
  obj := fun x => x = 0
  rel1 := fun _ => sorted = true
  ex1 := fun r x => x = 0 ∧ (r ≠ 2 ∨ p = true)
  ex2 := fun r x y => r = 1 ∧ x = y
  isThe := fun _ _ => False
  noneGreater := 0
  conceivable := 0
  greaterThan := 0
  existence := 2
  identity := 1

theorem polarity_defmax (p s : Bool) : DefMax (PolarityModel p s) := by
  intro x hx
  have hx' : x = 0 := hx
  subst x
  simp [PolarityModel, GW]

theorem polarity_denotes (p s : Bool) : Denotes (PolarityModel p s) := by
  refine ⟨0, ⟨rfl, ?_⟩, fun y hy => hy.1⟩
  simp [PolarityModel]

theorem polarity_sort_exact (p s : Bool) :
    SortNG (PolarityModel p s) ↔ s = true := Iff.rfl

theorem polarity_goal_exact (p s : Bool) :
    CommonGoal (PolarityModel p s) ↔ p = true := by
  constructor
  · rintro ⟨x, hx, he⟩
    simpa [PolarityModel] using he.2
  · intro hp
    obtain ⟨x, hx⟩ := polarity_denotes p s
    exact ⟨x, hx, hx.1.1, Or.inr hp⟩

theorem polarity_bridge (p s : Bool) : Bridge (PolarityModel p s) := by
  intro x y _
  simp [PolarityModel]

theorem b_c_no_p2_both_polarities :
    (∃ m : Signature (Fin 3), StructuralCore m ∧ Bridge m ∧ CommonGoal m) ∧
    (∃ m : Signature (Fin 3), StructuralCore m ∧ Bridge m ∧ ¬ CommonGoal m) := by
  refine ⟨⟨PolarityModel true true,
    ⟨polarity_defmax true true, rfl, polarity_denotes true true⟩,
    polarity_bridge true true, (polarity_goal_exact true true).mpr rfl⟩,
    ⟨PolarityModel false true,
    ⟨polarity_defmax false true, rfl, polarity_denotes false true⟩,
    polarity_bridge false true, ?_⟩⟩
  intro h
  exact Bool.noConfusion ((polarity_goal_exact false true).mp h)

theorem b_no_name_negative_without_sort :
    ∃ m : Signature (Fin 3),
      (∃ d : Fin 3 → Fin 3 → Prop, BNoName (WithDescription m d)) ∧
      Denotes m ∧ ¬ SortNG m ∧ ¬ CommonGoal m := by
  let m := PolarityModel false false
  have hs : ¬ SortNG m := by
    intro h
    exact Bool.noConfusion ((polarity_sort_exact false false).mp h)
  refine ⟨m, (b_no_name_projection_exact m).mpr
    ⟨polarity_defmax false false, polarity_denotes false false,
      fun h => False.elim (hs h)⟩, polarity_denotes false false, hs, ?_⟩
  intro h
  exact Bool.noConfusion ((polarity_goal_exact false false).mp h)

end OIT.AnselmPublishedInputs

#print axioms OIT.AnselmPublishedInputs.b_no_name_denotes
#print axioms OIT.AnselmPublishedInputs.b_no_name_sort_entails
#print axioms OIT.AnselmPublishedInputs.b_no_name_projection_exact
#print axioms OIT.AnselmPublishedInputs.b_no_p2_projection_exact
#print axioms OIT.AnselmPublishedInputs.c_no_p2_projection_exact
#print axioms OIT.AnselmPublishedInputs.b_p2_exact_on_structure
#print axioms OIT.AnselmPublishedInputs.c_p2_exact_on_structure
#print axioms OIT.AnselmPublishedInputs.polarity_defmax
#print axioms OIT.AnselmPublishedInputs.polarity_denotes
#print axioms OIT.AnselmPublishedInputs.polarity_sort_exact
#print axioms OIT.AnselmPublishedInputs.polarity_goal_exact
#print axioms OIT.AnselmPublishedInputs.polarity_bridge
#print axioms OIT.AnselmPublishedInputs.b_c_no_p2_both_polarities
#print axioms OIT.AnselmPublishedInputs.b_no_name_negative_without_sort


/-! 2022 alternative in Oppenheimer–Zalta, section 4, pp. 13–16
(author manuscript pagination), DOI 10.30965/26664275-bja10054.
P2Double uses the defined maximal predicate, relative to DefMax.
This is an object-guarded relational reconstruction, not full free
logic or the authors' definition of God. The authors already defend
non-redundancy of the revised three-premise argument.
-/
namespace OIT.AnselmPublishedInputs

def P2Prime (m : Signature D) : Prop :=
  ∀ x, m.obj x → ¬ m.ex1 m.existence x → GW m x

def P2Double (m : Signature D) : Prop :=
  ∀ x, Max m x → ¬ m.ex1 m.existence x → GW m x

def AllMaxReal (m : Signature D) : Prop :=
  ∀ x, Max m x → m.ex1 m.existence x

theorem prime_implies_double (m : Signature D) :
    P2Prime m → P2Double m :=
  fun h x hx hn => h x hx.1 hn

theorem double_exact (m : Signature D) (hd : DefMax m) :
    P2Double m ↔ AllMaxReal m := by
  classical
  constructor
  · intro h x hx
    by_contra hn
    exact max_no_gw m hd x hx (h x hx hn)
  · intro h x hx hn
    exact False.elim (hn (h x hx))

theorem common_implies_double (m : Signature D) :
    CommonGoal m → P2Double m := by
  rintro ⟨x, hx, he⟩ y hy hn
  have eq : y = x := hx.2 y hy
  subst y
  exact False.elim (hn he)

theorem double_with_denotation_exact (m : Signature D)
    (hd : DefMax m) (hu : Denotes m) :
    P2Double m ↔ CommonGoal m := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hu
    exact ⟨x, hx, (double_exact m hd).mp h x hx.1⟩
  · exact common_implies_double m

theorem double_gap_exact (m : Signature D) (hd : DefMax m) :
    (P2Double m ∧ ¬ CommonGoal m) ↔
    (AllMaxReal m ∧ ¬ Denotes m) := by
  constructor
  · rintro ⟨h, hn⟩
    exact ⟨(double_exact m hd).mp h,
      fun hu => hn ((double_with_denotation_exact m hd hu).mp h)⟩
  · rintro ⟨h, hn⟩
    exact ⟨(double_exact m hd).mpr h, fun ⟨x, hx, _⟩ => hn ⟨x, hx⟩⟩

theorem revised_2022_entails (m : Signature D) (hd : DefMax m)
    (hp : P1 m) (hc : Connected m) (h2 : P2Double m) :
    CommonGoal m :=
  (double_with_denotation_exact m hd
    (connected_implies_lemma2 m hd hc hp)).mp h2

-- Countermodels for the three pairwise subsets with DefMax fixed.
-- Each has a nonempty object sort. Coincidence of relation codes is
-- allowed by the guarded language; these are not full free-logic models.
def EmptyMax2022 : Signature Unit where
  obj := fun _ => True
  rel1 := fun _ => True
  ex1 := fun _ _ => False
  ex2 := fun _ _ _ => False
  isThe := fun _ _ => False
  noneGreater := ()
  conceivable := ()
  greaterThan := ()
  existence := ()
  identity := ()

theorem revised_missing_p1 :
    DefMax EmptyMax2022 ∧ Connected EmptyMax2022 ∧
    P2Double EmptyMax2022 ∧ ¬ P1 EmptyMax2022 ∧
    ¬ CommonGoal EmptyMax2022 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    simp [EmptyMax2022, GW]
  · intro x y _
    exact Or.inr (Or.inr (Subsingleton.elim x y))
  · intro x hx _
    exact False.elim hx.2
  · rintro ⟨x, hx⟩
    exact hx.2
  · rintro ⟨x, hx, _⟩
    exact hx.1.2

theorem prime_strict_at_empty_max :
    P2Double EmptyMax2022 ∧ ¬ P2Prime EmptyMax2022 := by
  refine ⟨revised_missing_p1.2.2.1, ?_⟩
  intro h
  obtain ⟨y, _, hg, _⟩ := h () trivial (fun h => h)
  exact hg

def ManyMax2022 : Signature Bool where
  obj := fun _ => True
  rel1 := fun _ => True
  ex1 := fun _ _ => True
  ex2 := fun _ _ _ => False
  isThe := fun _ _ => False
  noneGreater := false
  conceivable := false
  greaterThan := false
  existence := true
  identity := true

theorem revised_missing_connected :
    DefMax ManyMax2022 ∧ P1 ManyMax2022 ∧
    P2Double ManyMax2022 ∧ ¬ Connected ManyMax2022 ∧
    ¬ CommonGoal ManyMax2022 := by
  refine ⟨?_, ⟨false, trivial, trivial⟩, ?_, ?_, ?_⟩
  · intro x _
    simp [ManyMax2022, GW]
  · intro x _ hn
    exact False.elim (hn trivial)
  · intro h
    have hh := h false true ⟨trivial, trivial⟩
    simpa [ManyMax2022] using hh
  · rintro ⟨x, hx, _⟩
    have hf := hx.2 false ⟨trivial, trivial⟩
    have ht := hx.2 true ⟨trivial, trivial⟩
    exact Bool.noConfusion (hf.trans ht.symm)

theorem revised_missing_double :
    DefMax (PolarityModel false true) ∧ P1 (PolarityModel false true) ∧
    Connected (PolarityModel false true) ∧
    ¬ P2Double (PolarityModel false true) ∧
    ¬ CommonGoal (PolarityModel false true) := by
  have hd := polarity_defmax false true
  have hu := polarity_denotes false true
  have hn : ¬ CommonGoal (PolarityModel false true) := by
    intro h
    exact Bool.noConfusion ((polarity_goal_exact false true).mp h)
  refine ⟨hd, ?_, ?_, ?_, hn⟩
  · obtain ⟨x, hx⟩ := hu
    exact ⟨x, hx.1⟩
  · intro x y h
    exact Or.inr (Or.inr (h.1.trans h.2.symm))
  · intro hp
    exact hn ((double_with_denotation_exact _ hd hu).mp hp)

end OIT.AnselmPublishedInputs

#print axioms OIT.AnselmPublishedInputs.prime_implies_double
#print axioms OIT.AnselmPublishedInputs.double_exact
#print axioms OIT.AnselmPublishedInputs.common_implies_double
#print axioms OIT.AnselmPublishedInputs.double_with_denotation_exact
#print axioms OIT.AnselmPublishedInputs.double_gap_exact
#print axioms OIT.AnselmPublishedInputs.revised_2022_entails
#print axioms OIT.AnselmPublishedInputs.revised_missing_p1
#print axioms OIT.AnselmPublishedInputs.prime_strict_at_empty_max
#print axioms OIT.AnselmPublishedInputs.revised_missing_connected
#print axioms OIT.AnselmPublishedInputs.revised_missing_double


/-! Target-sensitivity experiment for manuscript v6 §§3.5–3.6.
Keep CBackground and P1; neither CLemma2 nor Connected is assumed.
Use the original definitions and exactness theorems above. -/
namespace OIT.AnselmPublishedInputs

def WeakGoal (m : Signature D) : Prop :=
  ∃ x, Max m x ∧ m.ex1 m.existence x

theorem weak_double_entails (m : Signature D) (hb : CBackground m)
    (hp : P1 m) (hd : P2Double m) : WeakGoal m := by
  obtain ⟨x, hx⟩ := hp
  exact ⟨x, hx, (double_exact m hb.1).mp hd x hx⟩

theorem weak_cp2_exact (m : Signature D) (hb : CBackground m) :
    CP2 m ↔ (Denotes m → WeakGoal m) := by
  constructor
  · intro hc hu
    obtain ⟨x, hx, he⟩ := (c_goal_exact m hb).mp ((c_p2_exact m hb).mp hc hu)
    exact ⟨x, hx.1, he⟩
  · intro hr
    apply (c_p2_exact m hb).mpr
    intro hu
    obtain ⟨x, hx⟩ := hu
    obtain ⟨y, hy, he⟩ := hr ⟨x, hx⟩
    have eq : y = x := hx.2 y hy
    subst y
    exact (c_goal_exact m hb).mpr ⟨x, hx, he⟩

theorem weak_double_implies_cp2 (m : Signature D) (hb : CBackground m) :
    P2Double m → CP2 m := by
  intro hd
  apply (weak_cp2_exact m hb).mpr
  rintro ⟨x, hx⟩
  exact ⟨x, hx.1, (double_exact m hb.1).mp hd x hx.1⟩

-- Two objects; both conceivable and maximal; empty greater-than slice;
-- actual equality on the identity slice; canonical descriptions.
-- The independent existence slice is parameterized by real.
def WeakRaw (real : Bool → Prop) : Signature Bool where
  obj := fun _ => True
  rel1 := fun _ => True
  ex1 := fun r x => r = false ∨ real x
  ex2 := fun r x y => r = true ∧ x = y
  isThe := fun _ _ => False
  noneGreater := false
  conceivable := false
  greaterThan := false
  existence := true
  identity := true

def WeakModel (real : Bool → Prop) : Signature Bool :=
  Normalized (WeakRaw real)

theorem weak_model_background (real : Bool → Prop) :
    CBackground (WeakModel real) := by
  have hb : Bridge (WeakRaw real) := by
    intro x y _
    simp [WeakRaw]
  refine ⟨?_, trivial, normalized_unique_ex (WeakRaw real) hb, hb⟩
  change DefMax (WeakRaw real)
  intro x _
  simp [WeakRaw, GW]

theorem weak_model_max (real : Bool → Prop) (x : Bool) :
    Max (WeakModel real) x :=
  ⟨trivial, Or.inl rfl⟩

theorem weak_model_p1 (real : Bool → Prop) : P1 (WeakModel real) :=
  ⟨false, weak_model_max real false⟩

theorem weak_model_no_denotation (real : Bool → Prop) :
    ¬ Denotes (WeakModel real) := by
  rintro ⟨x, hx⟩
  exact Bool.noConfusion
    ((hx.2 false (weak_model_max real false)).trans
      (hx.2 true (weak_model_max real true)).symm)

theorem weak_model_cp2 (real : Bool → Prop) : CP2 (WeakModel real) :=
  (weak_cp2_exact _ (weak_model_background real)).mpr
    (fun h => False.elim (weak_model_no_denotation real h))

theorem weak_model_goal_exact (real : Bool → Prop) :
    WeakGoal (WeakModel real) ↔ ∃ x, real x := by
  constructor
  · rintro ⟨x, _, he⟩
    exact ⟨x, by simpa [WeakModel, Normalized, WithDescription, WeakRaw] using he⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, weak_model_max real x, Or.inr hx⟩

theorem weak_model_double_exact (real : Bool → Prop) :
    P2Double (WeakModel real) ↔ ∀ x, real x := by
  rw [double_exact _ (weak_model_background real).1]
  constructor
  · intro h x
    have he := h x (weak_model_max real x)
    simpa [WeakModel, Normalized, WithDescription, WeakRaw] using he
  · intro h x _
    exact Or.inr (h x)

theorem weak_cp2_countermodel :
    ∃ m : Signature Bool, CBackground m ∧ P1 m ∧ CP2 m ∧
      ¬ WeakGoal m ∧ ¬ P2Double m := by
  let real : Bool → Prop := fun _ => False
  refine ⟨WeakModel real, weak_model_background real, weak_model_p1 real,
    weak_model_cp2 real, ?_, ?_⟩
  · intro h
    obtain ⟨_, hf⟩ := (weak_model_goal_exact real).mp h
    exact hf
  · intro h
    exact (weak_model_double_exact real).mp h false

theorem weak_mixed_countermodel :
    ∃ m : Signature Bool, CBackground m ∧ P1 m ∧ CP2 m ∧
      WeakGoal m ∧ ¬ P2Double m := by
  let real : Bool → Prop := fun x => x = false
  refine ⟨WeakModel real, weak_model_background real, weak_model_p1 real,
    weak_model_cp2 real, (weak_model_goal_exact real).mpr ⟨false, rfl⟩, ?_⟩
  intro h
  exact Bool.noConfusion ((weak_model_double_exact real).mp h true)

theorem weak_all_real_no_unique :
    ∃ m : Signature Bool, CBackground m ∧ P1 m ∧ CP2 m ∧
      P2Double m ∧ WeakGoal m ∧ ¬ CommonGoal m := by
  let real : Bool → Prop := fun _ => True
  refine ⟨WeakModel real, weak_model_background real, weak_model_p1 real,
    weak_model_cp2 real, (weak_model_double_exact real).mpr (fun _ => trivial),
    (weak_model_goal_exact real).mpr ⟨false, trivial⟩, ?_⟩
  rintro ⟨x, hx, _⟩
  exact weak_model_no_denotation real ⟨x, hx⟩

end OIT.AnselmPublishedInputs

#print axioms OIT.AnselmPublishedInputs.weak_double_entails
#print axioms OIT.AnselmPublishedInputs.weak_cp2_exact
#print axioms OIT.AnselmPublishedInputs.weak_double_implies_cp2
#print axioms OIT.AnselmPublishedInputs.weak_model_background
#print axioms OIT.AnselmPublishedInputs.weak_model_max
#print axioms OIT.AnselmPublishedInputs.weak_model_p1
#print axioms OIT.AnselmPublishedInputs.weak_model_no_denotation
#print axioms OIT.AnselmPublishedInputs.weak_model_cp2
#print axioms OIT.AnselmPublishedInputs.weak_model_goal_exact
#print axioms OIT.AnselmPublishedInputs.weak_model_double_exact
#print axioms OIT.AnselmPublishedInputs.weak_cp2_countermodel
#print axioms OIT.AnselmPublishedInputs.weak_mixed_countermodel
#print axioms OIT.AnselmPublishedInputs.weak_all_real_no_unique


/-! VI-6A: exact target-alignment conditions on the original guarded
signature. These are semantic conditions, not independently warranted
premises; in particular some conditions explicitly mention existence.
No claim that the original authors omitted their uniqueness premise. -/
namespace OIT.AnselmPublishedInputs

variable {D : Type}

def UniformMaxReal (m : Signature D) : Prop :=
  ∀ x y, Max m x → Max m y →
    m.ex1 m.existence x → m.ex1 m.existence y

theorem common_denotes_weak_exact (m : Signature D) :
    CommonGoal m ↔ Denotes m ∧ WeakGoal m := by
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨⟨x, hx⟩, ⟨x, hx.1, he⟩⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy, he⟩⟩
    have h : y = x := hx.2 y hy
    subst y
    exact ⟨x, hx, he⟩

theorem weak_implies_cp2 (m : Signature D) (hb : CBackground m) :
    WeakGoal m → CP2 m :=
  fun h => (weak_cp2_exact m hb).mpr (fun _ => h)

theorem common_cp2_mismatch_exact (m : Signature D)
    (hb : CBackground m) :
    (CP2 m ∧ ¬ CommonGoal m) ↔ ¬ Denotes m := by
  constructor
  · rintro ⟨hc, hn⟩ hu
    exact hn ((c_goal_exact m hb).mp ((c_p2_exact m hb).mp hc hu))
  · intro hn
    exact ⟨(weak_cp2_exact m hb).mpr (fun hu => False.elim (hn hu)),
      fun h => hn (common_denotes_weak_exact m |>.mp h).1⟩

theorem common_cp2_equiv_exact (m : Signature D)
    (hb : CBackground m) :
    (CommonGoal m ↔ CP2 m) ↔ Denotes m := by
  classical
  constructor
  · intro he
    by_contra hn
    have h := (common_cp2_mismatch_exact m hb).mpr hn
    exact h.2 (he.mpr h.1)
  · intro hu
    exact ⟨fun h => weak_implies_cp2 m hb
      ((common_denotes_weak_exact m).mp h).2,
      fun h => (c_goal_exact m hb).mp ((c_p2_exact m hb).mp h hu)⟩

theorem common_weak_equiv_exact (m : Signature D) :
    (CommonGoal m ↔ WeakGoal m) ↔ (WeakGoal m → Denotes m) := by
  constructor
  · intro h hr
    exact ((common_denotes_weak_exact m).mp (h.mpr hr)).1
  · intro h
    exact ⟨fun hq => ((common_denotes_weak_exact m).mp hq).2,
      fun hr => (common_denotes_weak_exact m).mpr ⟨h hr, hr⟩⟩

theorem weak_double_equiv_exact (m : Signature D)
    (hb : CBackground m) (hp : P1 m) :
    (WeakGoal m ↔ P2Double m) ↔ UniformMaxReal m := by
  constructor
  · intro h x y hx hy he
    exact (double_exact m hb.1).mp (h.mp ⟨x, hx, he⟩) y hy
  · intro hu
    refine ⟨?_, weak_double_entails m hb hp⟩
    rintro ⟨x, hx, he⟩
    exact (double_exact m hb.1).mpr (fun y hy => hu x y hx hy he)

theorem weak_cp2_equiv_exact (m : Signature D) (hb : CBackground m) :
    (WeakGoal m ↔ CP2 m) ↔ (¬ Denotes m → WeakGoal m) := by
  classical
  constructor
  · intro h hn
    exact h.mpr ((weak_cp2_exact m hb).mpr (fun hu => False.elim (hn hu)))
  · intro h
    refine ⟨weak_implies_cp2 m hb, ?_⟩
    intro hc
    by_cases hu : Denotes m
    · exact (weak_cp2_exact m hb).mp hc hu
    · exact h hu

theorem double_cp2_equiv_exact (m : Signature D) (hb : CBackground m) :
    (P2Double m ↔ CP2 m) ↔ (¬ Denotes m → AllMaxReal m) := by
  classical
  constructor
  · intro h hn
    exact (double_exact m hb.1).mp (h.mpr
      ((weak_cp2_exact m hb).mpr (fun hu => False.elim (hn hu))))
  · intro h
    refine ⟨weak_double_implies_cp2 m hb, ?_⟩
    intro hc
    by_cases hu : Denotes m
    · exact common_implies_double m
        ((c_goal_exact m hb).mp ((c_p2_exact m hb).mp hc hu))
    · exact (double_exact m hb.1).mpr (h hu)

theorem all_four_equiv_exact (m : Signature D)
    (hb : CBackground m) (hp : P1 m) :
    ((CommonGoal m ↔ P2Double m) ∧
      (P2Double m ↔ WeakGoal m) ∧ (WeakGoal m ↔ CP2 m)) ↔ Denotes m := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact (common_cp2_equiv_exact m hb).mp (h1.trans (h2.trans h3))
  · intro hu
    have h := (double_with_denotation_exact m hb.1 hu).symm
    have h' := common_weak_equiv_exact m |>.mpr (fun _ => hu)
    exact ⟨h, h.symm.trans h', h'.symm.trans
      ((common_cp2_equiv_exact m hb).mpr hu)⟩

theorem lemma2_denotation_on_base (m : Signature D)
    (hb : CBackground m) (hp : P1 m) :
    CLemma2 m ↔ Denotes m :=
  ⟨fun h => (c_lemma2_exact m hb.2.2.2).mp h hp,
    fun h => (c_lemma2_exact m hb.2.2.2).mpr (fun _ => h)⟩

-- Pairwise restoration does not imply full alignment:
-- all maximal objects exist but no unique maximal object exists.
theorem pairwise_not_full_alignment :
    ∃ m : Signature Bool, CBackground m ∧ P1 m ∧
      (P2Double m ↔ WeakGoal m) ∧ (WeakGoal m ↔ CP2 m) ∧
      ¬ (CommonGoal m ↔ CP2 m) := by
  let real : Bool → Prop := fun _ => True
  let m := WeakModel real
  have hb : CBackground m := weak_model_background real
  have hp : P1 m := weak_model_p1 real
  have hr : WeakGoal m := (weak_model_goal_exact real).mpr ⟨false, trivial⟩
  have hd : P2Double m := (weak_model_double_exact real).mpr (fun _ => trivial)
  exact ⟨m, hb, hp, ⟨fun _ => hr, fun _ => hd⟩,
    ⟨weak_implies_cp2 m hb, fun _ => hr⟩,
    fun h => weak_model_no_denotation real ((common_cp2_equiv_exact m hb).mp h)⟩

end OIT.AnselmPublishedInputs

#print axioms OIT.AnselmPublishedInputs.common_denotes_weak_exact
#print axioms OIT.AnselmPublishedInputs.weak_implies_cp2
#print axioms OIT.AnselmPublishedInputs.common_cp2_mismatch_exact
#print axioms OIT.AnselmPublishedInputs.common_cp2_equiv_exact
#print axioms OIT.AnselmPublishedInputs.common_weak_equiv_exact
#print axioms OIT.AnselmPublishedInputs.weak_double_equiv_exact
#print axioms OIT.AnselmPublishedInputs.weak_cp2_equiv_exact
#print axioms OIT.AnselmPublishedInputs.double_cp2_equiv_exact
#print axioms OIT.AnselmPublishedInputs.all_four_equiv_exact
#print axioms OIT.AnselmPublishedInputs.lemma2_denotation_on_base
#print axioms OIT.AnselmPublishedInputs.pairwise_not_full_alignment
