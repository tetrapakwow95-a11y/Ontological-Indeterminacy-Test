import Mathlib

/-!
OIT fourth review cycle II: object-domain reduction of the specific
description scope in Oppenheimer and Zalta's 2017 corrected web edition.
Source: https://mally.stanford.edu/cm/ontological-argument/
Original encoding: https://mally.stanford.edu/cm/ontological-argument/old/
This is a relational first-order semantic reconstruction for the fixed
description, not a verified translation of all sorted PROVER9 axioms.
The actual external prover comparison is a subsequent phase.
-/
namespace OIT.AnselmScopeAudit

structure Model (D : Type) where
  conceivable : D → Prop
  greater : D → D → Prop
  existsReal : D → Prop

variable {D : Type}

def GreaterWitness (m : Model D) (x : D) : Prop :=
  ∃ y, m.greater y x ∧ m.conceivable y

def Maximal (m : Model D) (x : D) : Prop :=
  m.conceivable x ∧ ¬ GreaterWitness m x

def UniqueMax (m : Model D) (x : D) : Prop :=
  Maximal m x ∧ ∀ y, Maximal m y → y = x

def Denotes (m : Model D) : Prop := ∃ x, UniqueMax m x

def Goal (m : Model D) : Prop := ∃ x, UniqueMax m x ∧ m.existsReal x

def Connected (m : Model D) : Prop :=
  ∀ x y, m.greater x y ∨ m.greater y x ∨ x = y

def P1 (m : Model D) : Prop := ∃ x, Maximal m x

-- Corrected 2017 computational guard (Argument C).
def WeakP2 (m : Model D) : Prop :=
  ¬ Goal m → ∀ x, UniqueMax m x → GreaterWitness m x

-- Russellian elimination of the atomic description in Argument D.
def StrongP2 (m : Model D) : Prop :=
  ¬ Goal m → ∃ x, UniqueMax m x ∧ GreaterWitness m x

-- Earlier local conditional, specialized to exact unique exemplification.
def OldGuard (m : Model D) : Prop :=
  ∀ x, UniqueMax m x → ¬ m.existsReal x → GreaterWitness m x

theorem no_greater (m : Model D) (x : D) (h : UniqueMax m x) :
    ¬ GreaterWitness m x := h.1.2

theorem unique_same (m : Model D) (x y : D)
    (hx : UniqueMax m x) (hy : UniqueMax m y) : x = y :=
  (hx.2 y hy.1).symm

theorem goal_denotes (m : Model D) (h : Goal m) : Denotes m := by
  obtain ⟨x, hx, _⟩ := h
  exact ⟨x, hx⟩

theorem connected_unique (m : Model D) (hc : Connected m) (h : P1 m) :
    Denotes m := by
  obtain ⟨x, hx⟩ := h
  refine ⟨x, hx, ?_⟩
  intro y hy
  rcases hc x y with hxy | hyx | he
  · exact False.elim (hy.2 ⟨x, hxy, hx.1⟩)
  · exact False.elim (hx.2 ⟨y, hyx, hy.1⟩)
  · exact he.symm

theorem weak_iff_denotation_conditional (m : Model D) :
    WeakP2 m ↔ (Denotes m → Goal m) := by
  classical
  constructor
  · intro hw hd
    by_contra hn
    obtain ⟨x, hx⟩ := hd
    exact no_greater m x hx (hw hn x hx)
  · intro h hn x hx
    exact False.elim (hn (h ⟨x, hx⟩))

theorem old_guard_iff_weak (m : Model D) : OldGuard m ↔ WeakP2 m := by
  constructor
  · intro h hn x hx
    exact h x hx (fun he => hn ⟨x, hx, he⟩)
  · intro h x hx hn
    apply h
    · rintro ⟨y, hy, he⟩
      have e := unique_same m y x hy hx
      subst y
      exact hn he
    · exact hx

theorem strong_iff_goal (m : Model D) : StrongP2 m ↔ Goal m := by
  classical
  constructor
  · intro h
    by_contra hn
    obtain ⟨x, hx, hg⟩ := h hn
    exact no_greater m x hx hg
  · intro h hn
    exact False.elim (hn h)

theorem corrected_entails (m : Model D) (hc : Connected m)
    (h1 : P1 m) (h2 : WeakP2 m) : Goal m :=
  (weak_iff_denotation_conditional m).mp h2 (connected_unique m hc h1)

theorem old_with_named_denotation_entails (m : Model D)
    (hd : Denotes m) (h : OldGuard m) : Goal m :=
  (weak_iff_denotation_conditional m).mp ((old_guard_iff_weak m).mp h) hd

theorem strong_entails_corrected_guard (m : Model D) :
    StrongP2 m → WeakP2 m := by
  intro h hn
  exact False.elim (hn ((strong_iff_goal m).mp h))

-- The scope difference is exactly the missing denotation obligation.
theorem scope_gap_exact (m : Model D) :
    WeakP2 m ∧ ¬ StrongP2 m ↔ ¬ Denotes m := by
  classical
  constructor
  · rintro ⟨hw, hs⟩ hd
    exact hs ((strong_iff_goal m).mpr ((weak_iff_denotation_conditional m).mp hw hd))
  · intro hn
    refine ⟨(weak_iff_denotation_conditional m).mpr (fun hd => False.elim (hn hd)), ?_⟩
    intro hs
    exact hn (goal_denotes m ((strong_iff_goal m).mp hs))

theorem denoting_scope_equivalence (m : Model D) (hd : Denotes m) :
    WeakP2 m ↔ StrongP2 m :=
  ⟨fun hw => (strong_iff_goal m).mpr ((weak_iff_denotation_conditional m).mp hw hd),
    strong_entails_corrected_guard m⟩

-- Nonempty object domains; real existence is a separate predicate.
def good : Model Unit := ⟨fun _ => True, fun _ _ => False, fun _ => True⟩
def unreal : Model Unit := ⟨fun _ => True, fun _ _ => False, fun _ => False⟩
def noMax : Model Unit := ⟨fun _ => False, fun _ _ => False, fun _ => True⟩
def tied : Model Bool := ⟨fun _ => True, fun _ _ => False, fun _ => True⟩

theorem unit_connected (m : Model Unit) : Connected m :=
  fun x y => Or.inr (Or.inr (Subsingleton.elim x y))

theorem good_unique : UniqueMax good () := by
  refine ⟨⟨True.intro, ?_⟩, ?_⟩
  · rintro ⟨y, h, _⟩
    exact h
  · intro y _
    exact Subsingleton.elim y ()

theorem good_goal : Goal good := ⟨(), good_unique, True.intro⟩

theorem good_full : Connected good ∧ P1 good ∧ WeakP2 good :=
  ⟨unit_connected good, ⟨(), good_unique.1⟩,
    strong_entails_corrected_guard good ((strong_iff_goal good).mpr good_goal)⟩

theorem unreal_max : P1 unreal := by
  refine ⟨(), True.intro, ?_⟩
  rintro ⟨y, h, _⟩
  exact h

theorem unreal_not_goal : ¬ Goal unreal := by
  rintro ⟨x, _, h⟩
  exact h

theorem noMax_not_p1 : ¬ P1 noMax := by
  rintro ⟨x, h, _⟩
  exact h

theorem noMax_not_denotes : ¬ Denotes noMax := by
  rintro ⟨x, hx⟩
  exact noMax_not_p1 ⟨x, hx.1⟩

theorem noMax_gap : WeakP2 noMax ∧ ¬ StrongP2 noMax :=
  (scope_gap_exact noMax).mpr noMax_not_denotes

theorem tied_max (x : Bool) : Maximal tied x := by
  refine ⟨True.intro, ?_⟩
  rintro ⟨y, h, _⟩
  exact h

theorem tied_not_denotes : ¬ Denotes tied := by
  rintro ⟨x, hx⟩
  cases x with
  | false =>
    have he : true = false := hx.2 true (tied_max true)
    cases he
  | true =>
    have he : false = true := hx.2 false (tied_max false)
    cases he

theorem tied_gap : WeakP2 tied ∧ ¬ StrongP2 tied :=
  (scope_gap_exact tied).mpr tied_not_denotes

-- Three deletion certificates for the corrected untrimmed premise set.
theorem omit_connected : P1 tied ∧ WeakP2 tied ∧ ¬ Goal tied :=
  ⟨⟨false, tied_max false⟩, tied_gap.1, fun h => tied_not_denotes (goal_denotes tied h)⟩

theorem omit_p1 : Connected noMax ∧ WeakP2 noMax ∧ ¬ Goal noMax :=
  ⟨unit_connected noMax, noMax_gap.1, fun h => noMax_not_denotes (goal_denotes noMax h)⟩

theorem omit_weak_p2 : Connected unreal ∧ P1 unreal ∧ ¬ Goal unreal :=
  ⟨unit_connected unreal, unreal_max, unreal_not_goal⟩

-- A common two-premise background admits both target polarities.
theorem fixed_domain_openness :
    (∃ m : Model Unit, Connected m ∧ P1 m ∧ Goal m) ∧
    (∃ m : Model Unit, Connected m ∧ P1 m ∧ ¬ Goal m) :=
  ⟨⟨good, good_full.1, good_full.2.1, good_goal⟩,
    ⟨unreal, omit_weak_p2⟩⟩

end OIT.AnselmScopeAudit

#print axioms OIT.AnselmScopeAudit.connected_unique
#print axioms OIT.AnselmScopeAudit.weak_iff_denotation_conditional
#print axioms OIT.AnselmScopeAudit.old_guard_iff_weak
#print axioms OIT.AnselmScopeAudit.strong_iff_goal
#print axioms OIT.AnselmScopeAudit.corrected_entails
#print axioms OIT.AnselmScopeAudit.old_with_named_denotation_entails
#print axioms OIT.AnselmScopeAudit.strong_entails_corrected_guard
#print axioms OIT.AnselmScopeAudit.scope_gap_exact
#print axioms OIT.AnselmScopeAudit.denoting_scope_equivalence
#print axioms OIT.AnselmScopeAudit.good_full
#print axioms OIT.AnselmScopeAudit.noMax_gap
#print axioms OIT.AnselmScopeAudit.tied_gap
#print axioms OIT.AnselmScopeAudit.omit_connected
#print axioms OIT.AnselmScopeAudit.omit_p1
#print axioms OIT.AnselmScopeAudit.omit_weak_p2
#print axioms OIT.AnselmScopeAudit.fixed_domain_openness
