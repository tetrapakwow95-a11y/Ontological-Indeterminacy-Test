import Mathlib

/-!
OIT — Evidence Graph Anchoring Audit.

A greatest fixed point of a predecessor-support operator permits cycles.
Weak graph connectivity to an evidence node does not guarantee directed
support from evidence. Directed reachability repairs that specific
defect, but is a stronger epistemic convention, not a universal account
of coherentist or externalist warrant. Evidence and edges remain inputs.
-/
namespace OIT.EvidenceGraphAnchoring

def Step {V : Type} (a e : V → Prop) (j : V → V → Prop)
    (s : V → Prop) (x : V) : Prop :=
  a x ∧ (e x ∨ ∃ y, s y ∧ j y x)

def Postfixed {V : Type} (a e : V → Prop) (j : V → V → Prop)
    (s : V → Prop) : Prop :=
  ∀ x, s x → Step a e j s x

-- Union of all postfixed predicates: the greatest fixed point.
def Greatest {V : Type} (a e : V → Prop) (j : V → V → Prop)
    (x : V) : Prop :=
  ∃ s : V → Prop, s x ∧ Postfixed a e j s

theorem greatest_contains {V : Type} (a e : V → Prop) (j : V → V → Prop)
    (s : V → Prop) (hs : Postfixed a e j s) (x : V) (hx : s x) :
    Greatest a e j x :=
  ⟨s, hx, hs⟩

theorem greatest_postfixed {V : Type} (a e : V → Prop) (j : V → V → Prop) :
    Postfixed a e j (Greatest a e j) := by
  intro x hx
  obtain ⟨s, hs, hp⟩ := hx
  obtain ⟨ha, he | ⟨y, hy, hj⟩⟩ := hp x hs
  · exact ⟨ha, Or.inl he⟩
  · exact ⟨ha, Or.inr ⟨y, ⟨s, hy, hp⟩, hj⟩⟩

theorem greatest_fixed {V : Type} (a e : V → Prop) (j : V → V → Prop)
    (x : V) : Greatest a e j x ↔ Step a e j (Greatest a e j) x := by
  constructor
  · exact greatest_postfixed a e j x
  · intro h
    let s : V → Prop := fun y => y = x ∨ Greatest a e j y
    refine ⟨s, Or.inl rfl, ?_⟩
    intro y hy
    have hy' : Step a e j (Greatest a e j) y := by
      rcases hy with hxy | hg
      · subst y
        exact h
      · exact greatest_postfixed a e j y hg
    obtain ⟨ha, he | ⟨z, hz, hj⟩⟩ := hy'
    · exact ⟨ha, Or.inl he⟩
    · exact ⟨ha, Or.inr ⟨z, Or.inr hz, hj⟩⟩

inductive Directed {V : Type} (a e : V → Prop) (j : V → V → Prop) : V → Prop
  | seed (x : V) : a x → e x → Directed a e j x
  | extend (x y : V) : Directed a e j x → a y → j x y → Directed a e j y

inductive Weak {V : Type} (a e : V → Prop) (j : V → V → Prop) : V → Prop
  | seed (x : V) : Greatest a e j x → e x → Weak a e j x
  | extend (x y : V) : Weak a e j x → Greatest a e j y →
      (j x y ∨ j y x) → Weak a e j y

theorem directed_postfixed {V : Type} (a e : V → Prop) (j : V → V → Prop) :
    Postfixed a e j (Directed a e j) := by
  intro x hx
  cases hx with
  | seed x ha he => exact ⟨ha, Or.inl he⟩
  | extend x y hx ha hj => exact ⟨ha, Or.inr ⟨x, hx, hj⟩⟩

theorem directed_greatest {V : Type} (a e : V → Prop) (j : V → V → Prop)
    (x : V) (h : Directed a e j x) : Greatest a e j x :=
  greatest_contains a e j (Directed a e j) (directed_postfixed a e j) x h

theorem directed_weak {V : Type} (a e : V → Prop) (j : V → V → Prop)
    (x : V) (h : Directed a e j x) : Weak a e j x := by
  induction h with
  | seed x ha he =>
    exact Weak.seed x (directed_greatest a e j x (Directed.seed x ha he)) he
  | extend x y hx ha hj ih =>
    exact Weak.extend x y ih
      (directed_greatest a e j y (Directed.extend x y hx ha hj)) (Or.inl hj)

theorem directed_has_evidence {V : Type} (a e : V → Prop) (j : V → V → Prop)
    (x : V) (h : Directed a e j x) : ∃ y, a y ∧ e y := by
  induction h with
  | seed x ha he => exact ⟨x, ha, he⟩
  | extend _ _ _ _ _ ih => exact ih

theorem directed_least_closed {V : Type} (a e : V → Prop) (j : V → V → Prop)
    (s : V → Prop) (hs : ∀ x, a x → e x → s x)
    (hc : ∀ x y, s x → a y → j x y → s y)
    (x : V) (h : Directed a e j x) : s x := by
  induction h with
  | seed x ha he => exact hs x ha he
  | extend x y _ ha hj ih => exact hc x y ih ha hj

-- Reverse anchoring: the unsupported cycle points TO evidence.
inductive Node where
  | ev | p | q | t | nt
  deriving DecidableEq

open Node

def Allowed (x : Node) : Prop := x ≠ t ∧ x ≠ nt
def Evidence (x : Node) : Prop := x = ev

inductive ReverseEdge : Node → Node → Prop where
  | pq : ReverseEdge p q
  | qp : ReverseEdge q p
  | pe : ReverseEdge p ev

theorem ev_allowed : Allowed ev := by simp [Allowed]
theorem p_allowed : Allowed p := by simp [Allowed]
theorem q_allowed : Allowed q := by simp [Allowed]

def Live (x : Node) : Prop := x = ev ∨ x = p ∨ x = q

theorem reverse_live_postfixed : Postfixed Allowed Evidence ReverseEdge Live := by
  intro x hx
  rcases hx with h | h | h
  · subst x
    exact ⟨ev_allowed, Or.inl rfl⟩
  · subst x
    exact ⟨p_allowed, Or.inr ⟨q, Or.inr (Or.inr rfl), ReverseEdge.qp⟩⟩
  · subst x
    exact ⟨q_allowed, Or.inr ⟨p, Or.inr (Or.inl rfl), ReverseEdge.pq⟩⟩

theorem reverse_ev_greatest : Greatest Allowed Evidence ReverseEdge ev :=
  greatest_contains Allowed Evidence ReverseEdge Live reverse_live_postfixed ev (Or.inl rfl)

theorem reverse_p_greatest : Greatest Allowed Evidence ReverseEdge p :=
  greatest_contains Allowed Evidence ReverseEdge Live reverse_live_postfixed p
    (Or.inr (Or.inl rfl))

theorem reverse_q_greatest : Greatest Allowed Evidence ReverseEdge q :=
  greatest_contains Allowed Evidence ReverseEdge Live reverse_live_postfixed q
    (Or.inr (Or.inr rfl))

theorem reverse_p_weak : Weak Allowed Evidence ReverseEdge p :=
  Weak.extend ev p (Weak.seed ev reverse_ev_greatest rfl)
    reverse_p_greatest (Or.inr ReverseEdge.pe)

theorem reverse_q_weak : Weak Allowed Evidence ReverseEdge q :=
  Weak.extend p q reverse_p_weak reverse_q_greatest (Or.inl ReverseEdge.pq)

theorem reverse_no_outgoing (x : Node) : ¬ ReverseEdge ev x := by
  intro h
  cases h

theorem reverse_directed_only_evidence (x : Node)
    (h : Directed Allowed Evidence ReverseEdge x) : x = ev := by
  induction h with
  | seed x _ he => exact he
  | extend x y _ _ hj ih =>
    subst x
    exact False.elim (reverse_no_outgoing y hj)

theorem reverse_p_not_directed : ¬ Directed Allowed Evidence ReverseEdge p := by
  intro h
  have he := reverse_directed_only_evidence p h
  cases he

theorem reverse_q_not_directed : ¬ Directed Allowed Evidence ReverseEdge q := by
  intro h
  have he := reverse_directed_only_evidence q h
  cases he

theorem reverse_anchoring_counterexample :
    Weak Allowed Evidence ReverseEdge p ∧ Weak Allowed Evidence ReverseEdge q ∧
      ¬ Directed Allowed Evidence ReverseEdge p ∧ ¬ Directed Allowed Evidence ReverseEdge q :=
  ⟨reverse_p_weak, reverse_q_weak, reverse_p_not_directed, reverse_q_not_directed⟩

-- Directed anchoring still permits cycles in the underlying graph,
-- provided at least one actual directed evidence path reaches them.
inductive ForwardEdge : Node → Node → Prop where
  | ep : ForwardEdge ev p
  | pq : ForwardEdge p q
  | qp : ForwardEdge q p

theorem forward_cycle_supported :
    Directed Allowed Evidence ForwardEdge p ∧
      Directed Allowed Evidence ForwardEdge q ∧
      ForwardEdge p q ∧ ForwardEdge q p := by
  have hp : Directed Allowed Evidence ForwardEdge p :=
    Directed.extend ev p (Directed.seed ev ev_allowed rfl) p_allowed ForwardEdge.ep
  exact ⟨hp, Directed.extend p q hp q_allowed ForwardEdge.pq,
    ForwardEdge.pq, ForwardEdge.qp⟩

-- Exclusion is about explicit graph nodes, not semantic independence.
theorem target_excluded {V : Type} (a e : V → Prop) (j : V → V → Prop)
    (x : V) (ha : ¬ a x) : ¬ Greatest a e j x :=
  fun h => ha (greatest_postfixed a e j x h).1

theorem graph_exclusion_not_target_independence :
    (¬ Greatest Allowed Evidence ForwardEdge t) ∧
      Directed Allowed Evidence ForwardEdge p :=
  ⟨target_excluded Allowed Evidence ForwardEdge t (fun h => h.1 rfl),
    forward_cycle_supported.1⟩

-- Identical text indices may have distinct hidden histories.
-- This is conditional on a genuinely different reference history;
-- nothing here proves that all informal texts are underdetermined.
theorem history_nonidentifiability {Text Hist : Type} (x : Text)
    (s1 s2 : Text → Hist) (hne : s1 x ≠ s2 x) :
    ¬ ∃ r : Text → Hist, (∀ y, r y = s1 y) ∧ (∀ y, r y = s2 y) := by
  rintro ⟨r, h1, h2⟩
  exact hne ((h1 x).symm.trans (h2 x))

end OIT.EvidenceGraphAnchoring

#print axioms OIT.EvidenceGraphAnchoring.greatest_contains
#print axioms OIT.EvidenceGraphAnchoring.greatest_postfixed
#print axioms OIT.EvidenceGraphAnchoring.greatest_fixed
#print axioms OIT.EvidenceGraphAnchoring.directed_postfixed
#print axioms OIT.EvidenceGraphAnchoring.directed_greatest
#print axioms OIT.EvidenceGraphAnchoring.directed_weak
#print axioms OIT.EvidenceGraphAnchoring.directed_has_evidence
#print axioms OIT.EvidenceGraphAnchoring.directed_least_closed
#print axioms OIT.EvidenceGraphAnchoring.ev_allowed
#print axioms OIT.EvidenceGraphAnchoring.p_allowed
#print axioms OIT.EvidenceGraphAnchoring.q_allowed
#print axioms OIT.EvidenceGraphAnchoring.reverse_live_postfixed
#print axioms OIT.EvidenceGraphAnchoring.reverse_ev_greatest
#print axioms OIT.EvidenceGraphAnchoring.reverse_p_greatest
#print axioms OIT.EvidenceGraphAnchoring.reverse_q_greatest
#print axioms OIT.EvidenceGraphAnchoring.reverse_p_weak
#print axioms OIT.EvidenceGraphAnchoring.reverse_q_weak
#print axioms OIT.EvidenceGraphAnchoring.reverse_no_outgoing
#print axioms OIT.EvidenceGraphAnchoring.reverse_directed_only_evidence
#print axioms OIT.EvidenceGraphAnchoring.reverse_p_not_directed
#print axioms OIT.EvidenceGraphAnchoring.reverse_q_not_directed
#print axioms OIT.EvidenceGraphAnchoring.reverse_anchoring_counterexample
#print axioms OIT.EvidenceGraphAnchoring.forward_cycle_supported
#print axioms OIT.EvidenceGraphAnchoring.target_excluded
#print axioms OIT.EvidenceGraphAnchoring.graph_exclusion_not_target_independence
#print axioms OIT.EvidenceGraphAnchoring.history_nonidentifiability
#eval Lean.versionString
