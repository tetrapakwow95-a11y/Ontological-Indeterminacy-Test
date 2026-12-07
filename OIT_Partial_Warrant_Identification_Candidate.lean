import Mathlib

/-!
OIT — Partial Warrant Identification.
Relative to a declared space of admissible histories and their actual
warrant predicate. Exact partial classification is possible without
assuming that every description identifies the warrant status.
No claim of effective computability or independent certification of
the history space or warrant predicate.
-/
namespace OIT.PartialWarrantIdentification

def Live {H D : Type} (obs : H → D) (d : D) : Prop :=
  ∃ h, obs h = d
def Yes {H D : Type} (obs : H → D) (i : H → Prop) (d : D) : Prop :=
  Live obs d ∧ ∀ h, obs h = d → i h
def No {H D : Type} (obs : H → D) (i : H → Prop) (d : D) : Prop :=
  Live obs d ∧ ∀ h, obs h = d → ¬ i h
def Mixed {H D : Type} (obs : H → D) (i : H → Prop) (d : D) : Prop :=
  (∃ h, obs h = d ∧ i h) ∧ (∃ h, obs h = d ∧ ¬ i h)

theorem yes_no_exclusive {H D : Type} (obs : H → D) (i : H → Prop)
    (d : D) (hy : Yes obs i d) (hn : No obs i d) : False := by
  obtain ⟨h, he⟩ := hy.1
  exact hn.2 h he (hy.2 h he)

theorem mixed_blocks_yes {H D : Type} (obs : H → D) (i : H → Prop)
    (d : D) (hm : Mixed obs i d) : ¬ Yes obs i d := by
  intro hy
  obtain ⟨h, he, hn⟩ := hm.2
  exact hn (hy.2 h he)

theorem mixed_blocks_no {H D : Type} (obs : H → D) (i : H → Prop)
    (d : D) (hm : Mixed obs i d) : ¬ No obs i d := by
  intro hn
  obtain ⟨h, he, hy⟩ := hm.1
  exact hn.2 h he hy

theorem live_trichotomy {H D : Type} (obs : H → D) (i : H → Prop)
    (d : D) (hl : Live obs d) :
    Yes obs i d ∨ No obs i d ∨ Mixed obs i d := by
  classical
  by_cases hp : ∀ h, obs h = d → i h
  · exact Or.inl ⟨hl, hp⟩
  · by_cases hn : ∀ h, obs h = d → ¬ i h
    · exact Or.inr (Or.inl ⟨hl, hn⟩)
    · apply Or.inr
      apply Or.inr
      constructor
      · by_contra he
        apply hn
        intro h hd hi
        exact he ⟨h, hd, hi⟩
      · by_contra he
        apply hp
        intro h hd
        by_contra hi
        exact he ⟨h, hd, hi⟩

theorem empty_distinct {H D : Type} (obs : H → D) (i : H → Prop)
    (d : D) (he : ¬ Live obs d) :
    ¬ Yes obs i d ∧ ¬ No obs i d ∧ ¬ Mixed obs i d := by
  refine ⟨fun h => he h.1, fun h => he h.1, ?_⟩
  intro hm
  obtain ⟨h, hd, _⟩ := hm.1
  exact he ⟨h, hd⟩

-- Every nonvacuous sound partial classifier is bounded by these
-- canonical positive and negative regions.
theorem maximal_sound_yes {H D : Type} (obs : H → D) (i : H → Prop)
    (r : D → Prop) (hl : ∀ d, r d → Live obs d)
    (hs : ∀ h, r (obs h) → i h) (d : D) (hr : r d) :
    Yes obs i d := by
  refine ⟨hl d hr, ?_⟩
  intro h he
  apply hs h
  rw [he]
  exact hr

theorem maximal_sound_no {H D : Type} (obs : H → D) (i : H → Prop)
    (r : D → Prop) (hl : ∀ d, r d → Live obs d)
    (hs : ∀ h, r (obs h) → ¬ i h) (d : D) (hr : r d) :
    No obs i d := by
  refine ⟨hl d hr, ?_⟩
  intro h he
  apply hs h
  rw [he]
  exact hr

theorem canonical_yes_sound {H D : Type} (obs : H → D) (i : H → Prop)
    (h : H) (hy : Yes obs i (obs h)) : i h :=
  hy.2 h rfl

theorem canonical_no_sound {H D : Type} (obs : H → D) (i : H → Prop)
    (h : H) (hn : No obs i (obs h)) : ¬ i h :=
  hn.2 h rfl

theorem mixed_iff_abstention {H D : Type} (obs : H → D) (i : H → Prop)
    (d : D) (hl : Live obs d) :
    Mixed obs i d ↔ (¬ Yes obs i d ∧ ¬ No obs i d) := by
  constructor
  · intro h
    exact ⟨mixed_blocks_yes obs i d h, mixed_blocks_no obs i d h⟩
  · intro h
    rcases live_trichotomy obs i d hl with hy | hn | hm
    · exact False.elim (h.1 hy)
    · exact False.elim (h.2 hn)
    · exact hm

-- Refinement: more informative descriptions preserve decided verdicts
-- on realized fibers; mixed fibers can split.
theorem refine_yes {H D F : Type} (fine : H → F) (coarse : F → D)
    (i : H → Prop) (h : H)
    (hy : Yes (fun x => coarse (fine x)) i (coarse (fine h))) :
    Yes fine i (fine h) := by
  refine ⟨⟨h, rfl⟩, ?_⟩
  intro x hx
  exact hy.2 x (congrArg coarse hx)

theorem refine_no {H D F : Type} (fine : H → F) (coarse : F → D)
    (i : H → Prop) (h : H)
    (hn : No (fun x => coarse (fine x)) i (coarse (fine h))) :
    No fine i (fine h) := by
  refine ⟨⟨h, rfl⟩, ?_⟩
  intro x hx
  exact hn.2 x (congrArg coarse hx)

theorem refine_mixed_implies_coarse {H D F : Type} (fine : H → F)
    (coarse : F → D) (i : H → Prop) (d : F)
    (hm : Mixed fine i d) : Mixed (fun x => coarse (fine x)) i (coarse d) := by
  obtain ⟨⟨x, hx, hi⟩, ⟨y, hy, hn⟩⟩ := hm
  exact ⟨⟨x, congrArg coarse hx, hi⟩, ⟨y, congrArg coarse hy, hn⟩⟩

theorem identity_no_mixed {H : Type} (i : H → Prop) (h : H) :
    ¬ Mixed (fun x : H => x) i h := by
  rintro ⟨⟨x, hx, hi⟩, ⟨y, hy, hn⟩⟩
  change x = h at hx
  change y = h at hy
  exact hn ((hx.trans hy.symm) ▸ hi)

def Public (_ : Bool) : Unit := ()
def Independent (h : Bool) : Prop := h = true

theorem public_mixed : Mixed Public Independent () :=
  ⟨⟨true, rfl, rfl⟩, ⟨false, rfl, by change (false : Bool) ≠ true; decide⟩⟩

theorem private_resolves :
    Yes (fun x : Bool => x) Independent true ∧
      No (fun x : Bool => x) Independent false := by
  refine ⟨⟨⟨true, rfl⟩, ?_⟩, ⟨⟨false, rfl⟩, ?_⟩⟩
  · intro h he
    exact he
  · intro h he hi
    change h = false at he
    change h = true at hi
    exact (by decide : (false : Bool) ≠ true) (he.symm.trans hi)

end OIT.PartialWarrantIdentification

#print axioms OIT.PartialWarrantIdentification.yes_no_exclusive
#print axioms OIT.PartialWarrantIdentification.mixed_blocks_yes
#print axioms OIT.PartialWarrantIdentification.mixed_blocks_no
#print axioms OIT.PartialWarrantIdentification.live_trichotomy
#print axioms OIT.PartialWarrantIdentification.empty_distinct
#print axioms OIT.PartialWarrantIdentification.maximal_sound_yes
#print axioms OIT.PartialWarrantIdentification.maximal_sound_no
#print axioms OIT.PartialWarrantIdentification.canonical_yes_sound
#print axioms OIT.PartialWarrantIdentification.canonical_no_sound
#print axioms OIT.PartialWarrantIdentification.mixed_iff_abstention
#print axioms OIT.PartialWarrantIdentification.refine_yes
#print axioms OIT.PartialWarrantIdentification.refine_no
#print axioms OIT.PartialWarrantIdentification.refine_mixed_implies_coarse
#print axioms OIT.PartialWarrantIdentification.identity_no_mixed
#print axioms OIT.PartialWarrantIdentification.public_mixed
#print axioms OIT.PartialWarrantIdentification.private_resolves
#eval Lean.versionString
