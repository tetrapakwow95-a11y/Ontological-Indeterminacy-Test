import Mathlib

/-!
OIT — qualitative explanatory burden audit (candidate).

A formal extension of GelExplanatoryAdvantageAudit. The objects compared
are sets of unresolved obligations, not numerical scores. The admissible
comparisons are total preorders monotone under inclusion. This is an
explicit normative assumption, not a theorem about actual explanation.
No assumption identifies a new premise with an unresolved obligation.
Set quantification belongs to the Lean metatheory, not the object logic.
The two-label example is illustrative and does not assign actual burdens
to Gel's or Oppy's philosophical theories.
-/
namespace OIT.GelQualitativeBurdenAudit

structure Comparison (A : Type) where
  le : Set A → Set A → Prop
  refl : ∀ s, le s s
  trans : ∀ s t u, le s t → le t u → le s u
  total : ∀ s t, le s t ∨ le t s
  mono : ∀ s t, s ⊆ t → le s t

def Strict {A : Type} (c : Comparison A) (s t : Set A) : Prop :=
  c.le s t ∧ ¬ c.le t s

def RobustLE {A : Type} (s t : Set A) : Prop :=
  ∀ c : Comparison A, c.le s t

def RobustStrict {A : Type} (s t : Set A) : Prop :=
  ∀ c : Comparison A, Strict c s t

-- A qualitative comparison: prioritize whether one particular
-- obligation is unresolved. No cardinality or weight is used.
def membershipOrder {A : Type} (a : A) : Comparison A where
  le s t := a ∈ s → a ∈ t
  refl _ h := h
  trans _ _ _ h₁ h₂ h := h₂ (h₁ h)
  total s t := by
    classical
    by_cases hs : a ∈ s
    · exact Or.inr (fun _ => hs)
    · exact Or.inl (fun h => (hs h).elim)
  mono _ _ h := fun ha => h ha

theorem exact_robust_inclusion {A : Type} (s t : Set A) :
    RobustLE s t ↔ s ⊆ t := by
  constructor
  · intro h a ha
    exact h (membershipOrder a) ha
  · intro h c
    exact c.mono s t h

theorem membership_strict {A : Type} (s t : Set A) (a : A)
    (hs : a ∉ s) (ht : a ∈ t) : Strict (membershipOrder a) s t :=
  ⟨fun h => (hs h).elim, fun h => hs (h ht)⟩

theorem exact_possible_strict {A : Type} (s t : Set A) :
    (∃ c : Comparison A, Strict c s t) ↔ ¬ t ⊆ s := by
  constructor
  · rintro ⟨c, h⟩ hsub
    exact h.2 (c.mono t s hsub)
  · intro h
    classical
    by_contra hn
    apply h
    intro a ha
    by_contra hs
    exact hn ⟨membershipOrder a, membership_strict s t a hs ha⟩

theorem incomparable_reversals {A : Type} (s t : Set A)
    (hst : ¬ s ⊆ t) (hts : ¬ t ⊆ s) :
    (∃ c : Comparison A, Strict c s t) ∧
    (∃ c : Comparison A, Strict c t s) :=
  ⟨(exact_possible_strict s t).mpr hts, (exact_possible_strict t s).mpr hst⟩

theorem equal_burdens_tied {A : Type} (s t : Set A) (h : s = t)
    (c : Comparison A) : c.le s t ∧ c.le t s := by
  subst t
  exact ⟨c.refl s, c.refl s⟩

-- Weak monotonicity permits an indiscriminate comparison. Hence even
-- proper inclusion cannot force strict preference in this larger class.
def indifferentOrder (A : Type) : Comparison A where
  le _ _ := True
  refl _ := True.intro
  trans _ _ _ _ _ := True.intro
  total _ _ := Or.inl True.intro
  mono _ _ _ := True.intro

theorem no_robust_strict_weak_class {A : Type} (s t : Set A) :
    ¬ RobustStrict s t :=
  fun h => (h (indifferentOrder A)).2 True.intro

def StrictlyMonotone {A : Type} (c : Comparison A) : Prop :=
  ∀ s t, s ⊆ t → ¬ t ⊆ s → Strict c s t

def StrongRobustStrict {A : Type} (s t : Set A) : Prop :=
  ∀ c : Comparison A, StrictlyMonotone c → Strict c s t

theorem proper_inclusion_strict {A : Type} (s t : Set A)
    (h : s ⊆ t) (hn : ¬ t ⊆ s) : StrongRobustStrict s t :=
  fun c hc => hc s t h hn

-- Qualitative lexicographic priority, not numerical weighting.
-- For two exhaustive labels this order is strictly inclusion-monotone.
def lexOrder {A : Type} (a b : A) : Comparison A where
  le s t := (a ∈ s → a ∈ t) ∧ ((a ∈ s ↔ a ∈ t) → (b ∈ s → b ∈ t))
  refl s := by
    constructor
    · exact fun h => h
    · exact fun _ h => h
  trans s t u h₁ h₂ := by
    constructor
    · exact fun h => h₂.1 (h₁.1 h)
    · intro he hb
      have e₁ : a ∈ s ↔ a ∈ t :=
        ⟨h₁.1, fun h => he.mpr (h₂.1 h)⟩
      have e₂ : a ∈ t ↔ a ∈ u :=
        ⟨h₂.1, fun h => h₁.1 (he.mpr h)⟩
      exact h₂.2 e₂ (h₁.2 e₁ hb)
  total s t := by
    classical
    tauto
  mono s t h := ⟨fun ha => h ha, fun _ hb => h hb⟩

theorem lex_strict_monotone {A : Type} (a b : A)
    (cover : ∀ x : A, x = a ∨ x = b) :
    StrictlyMonotone (lexOrder a b) := by
  intro s t hs hn
  refine ⟨(lexOrder a b).mono s t hs, ?_⟩
  intro hr
  change (a ∈ t → a ∈ s) ∧
    ((a ∈ t ↔ a ∈ s) → (b ∈ t → b ∈ s)) at hr
  apply hn
  intro x hx
  rcases cover x with h | h
  · subst x
    exact hr.1 hx
  · subst x
    exact hr.2 ⟨hr.1, fun ha => hs ha⟩ hx

theorem lex_primary_strict {A : Type} (a b : A) (s t : Set A)
    (hs : a ∉ s) (ht : a ∈ t) : Strict (lexOrder a b) s t := by
  constructor
  · change (a ∈ s → a ∈ t) ∧
      ((a ∈ s ↔ a ∈ t) → (b ∈ s → b ∈ t))
    exact ⟨fun h => (hs h).elim, fun he _ => (hs (he.mpr ht)).elim⟩
  · intro h
    change (a ∈ t → a ∈ s) ∧
      ((a ∈ t ↔ a ∈ s) → (b ∈ t → b ∈ s)) at h
    exact hs (h.1 ht)

-- Exact result on an exhaustive two-label universe, even when every
-- admissible comparison is strictly monotone on proper inclusion.
theorem two_label_exact_robust_strict {A : Type} (a b : A)
    (cover : ∀ x : A, x = a ∨ x = b) (s t : Set A) :
    StrongRobustStrict s t ↔ s ⊆ t ∧ ¬ t ⊆ s := by
  constructor
  · intro h
    have hn : ¬ t ⊆ s := fun hsub =>
      (h (lexOrder a b) (lex_strict_monotone a b cover)).2
        ((lexOrder a b).mono t s hsub)
    refine ⟨?_, hn⟩
    intro x hx
    classical
    by_contra hxt
    rcases cover x with hxa | hxb
    · subst x
      exact (h (lexOrder a b) (lex_strict_monotone a b cover)).2
        (lex_primary_strict a b t s hxt hx).1
    · subst x
      have cover' : ∀ y : A, y = b ∨ y = a := fun y => (cover y).symm
      exact (h (lexOrder b a) (lex_strict_monotone b a cover')).2
        (lex_primary_strict b a t s hxt hx).1
  · rintro ⟨hs, hn⟩
    exact proper_inclusion_strict s t hs hn

-- Local deductive gain alone does not determine obligation inclusion.
-- Here Number denotes the unanswered number-question and Bridge denotes
-- an independently unresolved warrant question, IF one actually exists.
inductive Obligation where
  | number | bridge
  deriving DecidableEq

def N : Set Obligation := {x : Obligation | x = Obligation.number}
def T : Set Obligation := {x : Obligation | x = Obligation.bridge}
def TSupported : Set Obligation := ∅

def NumberGain (s t : Set Obligation) : Prop :=
  Obligation.number ∉ s ∧ Obligation.number ∈ t

theorem two_labels (x : Obligation) :
    x = .number ∨ x = .bridge := by
  cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem number_gain : NumberGain T N := by
  change (Obligation.number ≠ Obligation.bridge) ∧
    (Obligation.number = Obligation.number)
  exact ⟨by decide, rfl⟩

theorem bridge_not_number : Obligation.bridge ∈ T ∧ Obligation.bridge ∉ N := by
  change (Obligation.bridge = Obligation.bridge) ∧
    (Obligation.bridge ≠ Obligation.number)
  exact ⟨rfl, by decide⟩

theorem burdens_incomparable : ¬ T ⊆ N ∧ ¬ N ⊆ T := by
  exact ⟨fun h => bridge_not_number.2 (h bridge_not_number.1),
    fun h => number_gain.1 (h number_gain.2)⟩

theorem number_priority : Strict (lexOrder Obligation.number Obligation.bridge) T N :=
  lex_primary_strict _ _ T N number_gain.1 number_gain.2

theorem bridge_priority : Strict (lexOrder Obligation.bridge Obligation.number) N T :=
  lex_primary_strict _ _ N T bridge_not_number.2 bridge_not_number.1

theorem strict_comparison_reversal :
    (∃ c : Comparison Obligation, StrictlyMonotone c ∧ Strict c T N) ∧
    (∃ c : Comparison Obligation, StrictlyMonotone c ∧ Strict c N T) :=
  ⟨⟨lexOrder .number .bridge, lex_strict_monotone _ _ two_labels, number_priority⟩,
   ⟨lexOrder .bridge .number, lex_strict_monotone _ _
       (fun x => (two_labels x).symm), bridge_priority⟩⟩

theorem number_gain_not_robust : NumberGain T N ∧ ¬ RobustLE T N :=
  ⟨number_gain, fun h => burdens_incomparable.1 ((exact_robust_inclusion T N).mp h)⟩

theorem number_gain_not_strong_robust : NumberGain T N ∧ ¬ StrongRobustStrict T N :=
  ⟨number_gain, fun h =>
    (bridge_priority.2
      (h (lexOrder .bridge .number)
        (lex_strict_monotone _ _ (fun x => (two_labels x).symm))).1)⟩

theorem supported_number_gain : NumberGain TSupported N := by
  change (¬ False) ∧ (Obligation.number = Obligation.number)
  exact ⟨fun h => h, rfl⟩

theorem supported_robust_strict : StrongRobustStrict TSupported N := by
  apply proper_inclusion_strict
  · intro x hx
    exact False.elim hx
  · intro h
    exact supported_number_gain.1 (h supported_number_gain.2)

theorem same_number_gain_different_robustness :
    NumberGain T N ∧ NumberGain TSupported N ∧
    ¬ StrongRobustStrict T N ∧ StrongRobustStrict TSupported N :=
  ⟨number_gain, supported_number_gain, number_gain_not_strong_robust.2,
    supported_robust_strict⟩

end OIT.GelQualitativeBurdenAudit

#print axioms OIT.GelQualitativeBurdenAudit.exact_robust_inclusion
#print axioms OIT.GelQualitativeBurdenAudit.membership_strict
#print axioms OIT.GelQualitativeBurdenAudit.exact_possible_strict
#print axioms OIT.GelQualitativeBurdenAudit.incomparable_reversals
#print axioms OIT.GelQualitativeBurdenAudit.equal_burdens_tied
#print axioms OIT.GelQualitativeBurdenAudit.no_robust_strict_weak_class
#print axioms OIT.GelQualitativeBurdenAudit.proper_inclusion_strict
#print axioms OIT.GelQualitativeBurdenAudit.lex_strict_monotone
#print axioms OIT.GelQualitativeBurdenAudit.lex_primary_strict
#print axioms OIT.GelQualitativeBurdenAudit.two_label_exact_robust_strict
#print axioms OIT.GelQualitativeBurdenAudit.two_labels
#print axioms OIT.GelQualitativeBurdenAudit.number_gain
#print axioms OIT.GelQualitativeBurdenAudit.bridge_not_number
#print axioms OIT.GelQualitativeBurdenAudit.burdens_incomparable
#print axioms OIT.GelQualitativeBurdenAudit.number_priority
#print axioms OIT.GelQualitativeBurdenAudit.bridge_priority
#print axioms OIT.GelQualitativeBurdenAudit.strict_comparison_reversal
#print axioms OIT.GelQualitativeBurdenAudit.number_gain_not_robust
#print axioms OIT.GelQualitativeBurdenAudit.number_gain_not_strong_robust
#print axioms OIT.GelQualitativeBurdenAudit.supported_number_gain
#print axioms OIT.GelQualitativeBurdenAudit.supported_robust_strict
#print axioms OIT.GelQualitativeBurdenAudit.same_number_gain_different_robustness
#eval Lean.versionString
