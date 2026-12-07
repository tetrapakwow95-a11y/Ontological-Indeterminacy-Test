import Mathlib

/-!
OIT — Criterion Choice Audit.
Evidence about criteria is separated from the world-level consequences
of those criteria. Neutral selection is relative to the specified
criterion-evidence equivalence, not an unconditional epistemic norm.
-/
namespace OIT.CriterionChoice

abbrev Claim (W : Type) := W → Prop
def Entails {W : Type} (g q : Claim W) : Prop := ∀ w, g w → q w
def Sat {W : Type} (g : Claim W) : Prop := ∃ w, g w
def Agree {C I : Type} (e : I → C → Prop) (a : I → Prop) (c d : C) : Prop :=
  ∀ i, a i → (e i c ↔ e i d)
def Neutral {C I : Type} (e : I → C → Prop) (a : I → Prop)
    (b s : C → Prop) : Prop :=
  ∀ c d, b c → b d → Agree e a c d → (s c ↔ s d)
def Choice {C I : Type} (e : I → C → Prop) (a : I → Prop)
    (b s : C → Prop) : Prop :=
  (∃ c, b c ∧ s c) ∧ Neutral e a b s
def Supports {C W : Type} (b s : C → Prop) (g : C → Claim W)
    (q : Claim W) : Prop := ∀ c, b c → s c → Entails (g c) q
def Good {C W : Type} (g : C → Claim W) (q : Claim W) : C → Prop :=
  fun c => Entails (g c) q
def Fiber {C I : Type} (e : I → C → Prop) (a : I → Prop) (c : C) : C → Prop :=
  fun d => Agree e a c d

theorem agree_refl {C I : Type} (e : I → C → Prop) (a : I → Prop) (c : C) :
    Agree e a c c := fun _ _ => Iff.rfl

theorem agree_symm {C I : Type} (e : I → C → Prop) (a : I → Prop) (c d : C)
    (h : Agree e a c d) : Agree e a d c := fun i hi => (h i hi).symm

theorem agree_trans {C I : Type} (e : I → C → Prop) (a : I → Prop) (c d k : C)
    (h : Agree e a c d) (j : Agree e a d k) : Agree e a c k :=
  fun i hi => (h i hi).trans (j i hi)

theorem fiber_neutral {C I : Type} (e : I → C → Prop) (a : I → Prop)
    (b : C → Prop) (c : C) : Neutral e a b (Fiber e a c) := by
  intro x y _ _ h
  constructor
  · intro hx
    exact agree_trans e a c x y hx h
  · intro hy
    exact agree_trans e a c y x hy (agree_symm e a x y h)

theorem fiber_choice {C I : Type} (e : I → C → Prop) (a : I → Prop)
    (b : C → Prop) (c : C) (hc : b c) : Choice e a b (Fiber e a c) :=
  ⟨⟨c, hc, agree_refl e a c⟩, fiber_neutral e a b c⟩

theorem choice_support_exact {C I W : Type} (e : I → C → Prop) (a : I → Prop)
    (b : C → Prop) (g : C → Claim W) (q : Claim W) :
    (∃ s, Choice e a b s ∧ Supports b s g q) ↔
      ∃ c, b c ∧ ∀ d, b d → Agree e a c d → Entails (g d) q := by
  constructor
  · rintro ⟨s, ⟨⟨c, hc, hs⟩, hn⟩, hp⟩
    exact ⟨c, hc, fun d hd he => hp d hd ((hn c d hc hd he).mp hs)⟩
  · rintro ⟨c, hc, hp⟩
    exact ⟨Fiber e a c, fiber_choice e a b c hc, fun d hd he => hp d hd he⟩

theorem mixed_fibers_block {C I W : Type} (e : I → C → Prop) (a : I → Prop)
    (b : C → Prop) (g : C → Claim W) (q : Claim W)
    (h : ∀ c, b c → ∃ d, b d ∧ Agree e a c d ∧ ¬ Entails (g d) q) :
    ¬ ∃ s, Choice e a b s ∧ Supports b s g q := by
  intro he
  obtain ⟨c, hc, hp⟩ := (choice_support_exact e a b g q).mp he
  obtain ⟨d, hd, ha, hn⟩ := h c hc
  exact hn (hp d hd ha)

theorem opposing_support_exclusive {C W : Type} (b s : C → Prop)
    (g : C → Claim W) (q : Claim W) (c : C) (hc : b c) (hs : s c)
    (hl : Sat (g c)) (hp : Supports b s g q)
    (hn : Supports b s g (fun w => ¬ q w)) : False := by
  obtain ⟨w, hw⟩ := hl
  exact hn c hc hs w hw (hp c hc hs w hw)

theorem indistinguishable_opponents {C I W : Type} (e : I → C → Prop)
    (a : I → Prop) (b s : C → Prop) (g : C → Claim W) (q : Claim W)
    (c d : C) (hc : b c) (hd : b d) (he : Agree e a c d)
    (hn : Neutral e a b s) (hl : Sat (g d))
    (ho : Entails (g d) (fun w => ¬ q w)) (hp : Supports b s g q) :
    ¬ s c := by
  intro hs
  have hsd := (hn c d hc hd he).mp hs
  obtain ⟨w, hw⟩ := hl
  exact ho w hw (hp d hd hsd w hw)

theorem more_evidence_agreement {C I : Type} (e : I → C → Prop)
    (a a' : I → Prop) (h : ∀ i, a i → a' i) (c d : C)
    (he : Agree e a' c d) : Agree e a c d :=
  fun i hi => he i (h i hi)

theorem more_evidence_preserves_choice {C I : Type} (e : I → C → Prop)
    (a a' : I → Prop) (b s : C → Prop) (h : ∀ i, a i → a' i)
    (hc : Choice e a b s) : Choice e a' b s :=
  ⟨hc.1, fun c d hb hd he => hc.2 c d hb hd (more_evidence_agreement e a a' h c d he)⟩

theorem good_neutral_selects {C I W : Type} (e : I → C → Prop) (a : I → Prop)
    (b : C → Prop) (g : C → Claim W) (q : Claim W)
    (hn : Neutral e a b (Good g q)) (he : ∃ c, b c ∧ Good g q c) :
    ∃ s, Choice e a b s ∧ Supports b s g q :=
  ⟨Good g q, ⟨he, hn⟩, fun _ _ h => h⟩

def All (_ : Bool) : Prop := True
def NoEvidence (_ : Bool) : Prop := False
def Evidence (i c : Bool) : Prop := i = true ∧ c = true
def Base (c w : Bool) : Prop := w = c
def Target (w : Bool) : Prop := w = true
def Pos (c : Bool) : Prop := c = true
def Neg (c : Bool) : Prop := c = false

theorem all_live (c : Bool) : Sat (Base c) := ⟨c, rfl⟩

theorem no_evidence_agree (c d : Bool) : Agree Evidence NoEvidence c d :=
  fun _ h => False.elim h

theorem positive_support : Supports All Pos Base Target :=
  fun _ _ hc _ hw => hw.trans hc

theorem negative_support : Supports All Neg Base (fun w => ¬ Target w) := by
  intro c _ hc w hw hq
  change c = false at hc
  change w = c at hw
  change w = true at hq
  exact (by decide : (false : Bool) ≠ true) ((hw.trans hc).symm.trans hq)

theorem no_evidence_blocks_positive :
    ¬ ∃ s, Choice Evidence NoEvidence All s ∧ Supports All s Base Target := by
  apply mixed_fibers_block
  intro c _
  refine ⟨false, True.intro, no_evidence_agree c false, ?_⟩
  intro h
  have hh := h false rfl
  change (false : Bool) = true at hh
  exact (by decide : (false : Bool) ≠ true) hh

theorem no_evidence_blocks_negative :
    ¬ ∃ s, Choice Evidence NoEvidence All s ∧
      Supports All s Base (fun w => ¬ Target w) := by
  apply mixed_fibers_block
  intro c _
  refine ⟨true, True.intro, no_evidence_agree c true, ?_⟩
  intro h
  exact h true rfl rfl

theorem all_evidence_same (c d : Bool) (h : Agree Evidence All c d) : c = d := by
  have hh := h true True.intro
  cases c <;> cases d
  · rfl
  · exfalso
    have hz : Evidence true false := hh.mpr ⟨rfl, rfl⟩
    exact (by decide : (false : Bool) ≠ true) hz.2
  · exfalso
    have hz : Evidence true false := hh.mp ⟨rfl, rfl⟩
    exact (by decide : (false : Bool) ≠ true) hz.2
  · rfl

theorem all_evidence_neutral (s : Bool → Prop) : Neutral Evidence All All s := by
  intro c d _ _ h
  rw [all_evidence_same c d h]

theorem positive_choice : Choice Evidence All All Pos :=
  ⟨⟨true, True.intro, rfl⟩, all_evidence_neutral Pos⟩

theorem negative_choice : Choice Evidence All All Neg :=
  ⟨⟨false, True.intro, rfl⟩, all_evidence_neutral Neg⟩

theorem evidence_does_not_choose_direction :
    (∀ c, Sat (Base c)) ∧
      (∃ s, Choice Evidence All All s ∧ Supports All s Base Target) ∧
      (∃ s, Choice Evidence All All s ∧ Supports All s Base (fun w => ¬ Target w)) :=
  ⟨all_live, ⟨Pos, positive_choice, positive_support⟩,
    ⟨Neg, negative_choice, negative_support⟩⟩

end OIT.CriterionChoice

#print axioms OIT.CriterionChoice.agree_refl
#print axioms OIT.CriterionChoice.agree_symm
#print axioms OIT.CriterionChoice.agree_trans
#print axioms OIT.CriterionChoice.fiber_neutral
#print axioms OIT.CriterionChoice.fiber_choice
#print axioms OIT.CriterionChoice.choice_support_exact
#print axioms OIT.CriterionChoice.mixed_fibers_block
#print axioms OIT.CriterionChoice.opposing_support_exclusive
#print axioms OIT.CriterionChoice.indistinguishable_opponents
#print axioms OIT.CriterionChoice.more_evidence_agreement
#print axioms OIT.CriterionChoice.more_evidence_preserves_choice
#print axioms OIT.CriterionChoice.good_neutral_selects
#print axioms OIT.CriterionChoice.all_live
#print axioms OIT.CriterionChoice.no_evidence_agree
#print axioms OIT.CriterionChoice.positive_support
#print axioms OIT.CriterionChoice.negative_support
#print axioms OIT.CriterionChoice.no_evidence_blocks_positive
#print axioms OIT.CriterionChoice.no_evidence_blocks_negative
#print axioms OIT.CriterionChoice.all_evidence_same
#print axioms OIT.CriterionChoice.all_evidence_neutral
#print axioms OIT.CriterionChoice.positive_choice
#print axioms OIT.CriterionChoice.negative_choice
#print axioms OIT.CriterionChoice.evidence_does_not_choose_direction
#eval Lean.versionString
