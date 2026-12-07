import Mathlib

/-!
OIT — Meta-Criterion Grounding Audit.
A justification rule is not itself an independently certified starting
point. This module compares finite derivations from explicitly supplied
anchors with mere predecessor closure. All claims are conditional on
the chosen justification relation and anchor predicate.
-/
namespace OIT.MetaCriterionGrounding

def Closed {C : Type} (j : C → C → Prop) (d : C → Prop) : Prop :=
  ∀ c, d c → ∃ k, d k ∧ j k c

inductive Grounded {C : Type} (j : C → C → Prop) (a : C → Prop) : C → Prop
  | anchor (c : C) : a c → Grounded j a c
  | step (c k : C) : j k c → Grounded j a k → Grounded j a c

def RuleClosed {C : Type} (j : C → C → Prop) (s : C → Prop) : Prop :=
  ∀ k c, j k c → s k → s c

def Local {C : Type} (j : C → C → Prop) (a d : C → Prop) : Prop :=
  ∀ c, d c → a c ∨ ∃ k, d k ∧ j k c

theorem grounded_rule_closed {C : Type} (j : C → C → Prop) (a : C → Prop) :
    RuleClosed j (Grounded j a) :=
  fun k c h hk => Grounded.step c k h hk

theorem grounded_least {C : Type} (j : C → C → Prop) (a s : C → Prop)
    (ha : ∀ c, a c → s c) (hs : RuleClosed j s)
    (c : C) (h : Grounded j a c) : s c := by
  induction h with
  | anchor x hx => exact ha x hx
  | step x k hj _ ih => exact hs k x hj ih

theorem grounded_requires_anchor {C : Type} (j : C → C → Prop) (a : C → Prop)
    (c : C) (h : Grounded j a c) : ∃ k, a k := by
  induction h with
  | anchor x hx => exact ⟨x, hx⟩
  | step _ _ _ _ ih => exact ih

theorem no_anchors_no_grounding {C : Type} (j : C → C → Prop) (a : C → Prop)
    (ha : ∀ c, ¬ a c) (c : C) : ¬ Grounded j a c := by
  intro h
  obtain ⟨k, hk⟩ := grounded_requires_anchor j a c h
  exact ha k hk

theorem grounded_monotone {C : Type} (j : C → C → Prop) (a b : C → Prop)
    (h : ∀ c, a c → b c) (c : C) (hc : Grounded j a c) :
    Grounded j b c :=
  grounded_least j a (Grounded j b) (fun k hk => Grounded.anchor k (h k hk))
    (grounded_rule_closed j b) c hc

theorem grounded_local {C : Type} (j : C → C → Prop) (a : C → Prop) :
    Local j a (Grounded j a) := by
  intro c h
  cases h with
  | anchor x hx => exact Or.inl hx
  | step x k hj hk => exact Or.inr ⟨k, hk, hj⟩

theorem local_wf_grounded {C : Type} (j : C → C → Prop) (a d : C → Prop)
    (hw : WellFounded j) (hl : Local j a d) (c : C) :
    d c → Grounded j a c := by
  apply hw.induction c
  intro x ih hx
  rcases hl x hx with ha | ⟨k, hk, hj⟩
  · exact Grounded.anchor x ha
  · exact Grounded.step x k hj (ih k hj hk)

theorem closed_wf_empty {C : Type} (j : C → C → Prop) (d : C → Prop)
    (hw : WellFounded j) (hc : Closed j d) : ∀ c, ¬ d c := by
  intro c
  apply hw.induction c
  intro x ih hx
  obtain ⟨k, hk, hj⟩ := hc x hx
  exact ih k hj hk

theorem local_without_anchors_closed {C : Type} (j : C → C → Prop)
    (a d : C → Prop) (ha : ∀ c, ¬ a c) (hl : Local j a d) : Closed j d := by
  intro c hc
  rcases hl c hc with hx | hx
  · exact False.elim (ha c hx)
  · exact hx

theorem unsupported_local_not_wf {C : Type} (j : C → C → Prop)
    (a d : C → Prop) (ha : ∀ c, ¬ a c) (hl : Local j a d)
    (hd : ∃ c, d c) : ¬ WellFounded j := by
  intro hw
  obtain ⟨c, hc⟩ := hd
  exact closed_wf_empty j d hw (local_without_anchors_closed j a d ha hl) c hc

-- Replacing an anchor by a finite justification from other anchors
-- preserves grounding, but presupposes those replacement anchors.
theorem anchor_substitution {C : Type} (j : C → C → Prop) (a b : C → Prop)
    (h : ∀ c, a c → Grounded j b c) (c : C) (hc : Grounded j a c) :
    Grounded j b c :=
  grounded_least j a (Grounded j b) h (grounded_rule_closed j b) c hc

theorem anchor_substitution_exact {C : Type} (j : C → C → Prop) (a b : C → Prop) :
    (∀ c, Grounded j a c → Grounded j b c) ↔
      (∀ c, a c → Grounded j b c) := by
  constructor
  · intro h c hc
    exact h c (Grounded.anchor c hc)
  · intro h c hc
    exact anchor_substitution j a b h c hc

def NoAnchor {C : Type} (_ : C) : Prop := False
def All {C : Type} (_ : C) : Prop := True
def Cycle (k c : Bool) : Prop := k ≠ c
def Ascending (k c : Nat) : Prop := k = c + 1

theorem cycle_closed : Closed Cycle All := by
  intro c _
  cases c
  · exact ⟨true, True.intro, by change (true : Bool) ≠ false; decide⟩
  · exact ⟨false, True.intro, by change (false : Bool) ≠ true; decide⟩

theorem ascending_closed : Closed Ascending All :=
  fun c _ => ⟨c + 1, True.intro, rfl⟩

theorem ascending_irreflexive (c : Nat) : ¬ Ascending c c := by
  unfold Ascending
  omega

theorem cycle_local : Local Cycle NoAnchor All :=
  fun c hc => Or.inr (cycle_closed c hc)

theorem ascending_local : Local Ascending NoAnchor All :=
  fun c hc => Or.inr (ascending_closed c hc)

theorem cycle_ungrounded (c : Bool) : ¬ Grounded Cycle NoAnchor c :=
  no_anchors_no_grounding Cycle NoAnchor (fun _ h => h) c

theorem ascending_ungrounded (c : Nat) : ¬ Grounded Ascending NoAnchor c :=
  no_anchors_no_grounding Ascending NoAnchor (fun _ h => h) c

theorem acyclic_direction_not_grounding :
    (∀ c, ¬ Ascending c c) ∧ Closed Ascending All ∧
      (∀ c, ¬ Grounded Ascending NoAnchor c) :=
  ⟨ascending_irreflexive, ascending_closed, ascending_ungrounded⟩

-- A finite chain can end at any chosen supplied anchor.
def Descending (k c : Nat) : Prop := c = k + 1
def At (n k : Nat) : Prop := k = n

theorem finite_anchor_chain (n m : Nat) : Grounded Descending (At n) (n + m) := by
  induction m with
  | zero => exact Grounded.anchor _ (by simp [At])
  | succ m ih =>
    apply Grounded.step (n + (m + 1)) (n + m)
    · unfold Descending
      omega
    · exact ih

theorem every_finite_depth_possible (m : Nat) :
    Grounded Descending (At 0) m := by
  simpa using finite_anchor_chain 0 m

theorem finite_depth_does_not_remove_anchors (m : Nat) :
    Grounded Descending (At 0) m ∧ ¬ Grounded Descending NoAnchor m :=
  ⟨every_finite_depth_possible m,
   no_anchors_no_grounding Descending NoAnchor (fun _ h => h) m⟩

-- An independently certified anchor cannot be inferred merely from a
-- well-founded justification relation: the graph may have no edges.
def NoEdge (_ _ : Bool) : Prop := False

theorem no_edge_wf : WellFounded NoEdge := by
  constructor
  intro c
  apply Acc.intro
  intro k hk
  exact False.elim hk

theorem wf_not_grounding :
    WellFounded NoEdge ∧ (∀ c, ¬ Grounded NoEdge NoAnchor c) :=
  ⟨no_edge_wf, no_anchors_no_grounding NoEdge NoAnchor (fun _ h => h)⟩

end OIT.MetaCriterionGrounding

#print axioms OIT.MetaCriterionGrounding.grounded_rule_closed
#print axioms OIT.MetaCriterionGrounding.grounded_least
#print axioms OIT.MetaCriterionGrounding.grounded_requires_anchor
#print axioms OIT.MetaCriterionGrounding.no_anchors_no_grounding
#print axioms OIT.MetaCriterionGrounding.grounded_monotone
#print axioms OIT.MetaCriterionGrounding.grounded_local
#print axioms OIT.MetaCriterionGrounding.local_wf_grounded
#print axioms OIT.MetaCriterionGrounding.closed_wf_empty
#print axioms OIT.MetaCriterionGrounding.local_without_anchors_closed
#print axioms OIT.MetaCriterionGrounding.unsupported_local_not_wf
#print axioms OIT.MetaCriterionGrounding.anchor_substitution
#print axioms OIT.MetaCriterionGrounding.anchor_substitution_exact
#print axioms OIT.MetaCriterionGrounding.cycle_closed
#print axioms OIT.MetaCriterionGrounding.ascending_closed
#print axioms OIT.MetaCriterionGrounding.ascending_irreflexive
#print axioms OIT.MetaCriterionGrounding.cycle_local
#print axioms OIT.MetaCriterionGrounding.ascending_local
#print axioms OIT.MetaCriterionGrounding.cycle_ungrounded
#print axioms OIT.MetaCriterionGrounding.ascending_ungrounded
#print axioms OIT.MetaCriterionGrounding.acyclic_direction_not_grounding
#print axioms OIT.MetaCriterionGrounding.finite_anchor_chain
#print axioms OIT.MetaCriterionGrounding.every_finite_depth_possible
#print axioms OIT.MetaCriterionGrounding.finite_depth_does_not_remove_anchors
#print axioms OIT.MetaCriterionGrounding.no_edge_wf
#print axioms OIT.MetaCriterionGrounding.wf_not_grounding
#eval Lean.versionString
