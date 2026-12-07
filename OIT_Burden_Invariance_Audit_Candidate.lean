import Mathlib

/-!
OIT — Burden Invariance Audit (candidate).

Semantic consequence is defined on a fixed class of interpretations.
The object logic is not enriched with second-order quantification;
claims, sets and presentations are handled in the Lean metatheory.

A presentation is a finite list of interpreted claims. Its semantic
content is their conjunction. We distinguish raw premise count from
semantic content and prove an exact factorization criterion for
presentation-invariant assignments.

The illustrative burden consists of all consequences of a theory not
entailed by a designated evidence class. This is deductive non-support,
not a definition of causal explanation or epistemic warrant. In
particular, invariance alone does not choose a privileged obligation
catalogue or a philosophical standard of independent justification.
-/
namespace OIT.BurdenInvarianceAudit

abbrev Claim (W : Type) := W → Prop
abbrev Presentation (W : Type) := List (Claim W)

def Entails {W : Type} (g q : Claim W) : Prop :=
  ∀ w, g w → q w

def Equivalent {W : Type} (g h : Claim W) : Prop :=
  ∀ w, g w ↔ h w

def Models {W : Type} : Presentation W → Claim W
  | [], _ => True
  | p :: ps, w => p w ∧ Models ps w

def SameContent {W : Type} (xs ys : Presentation W) : Prop :=
  Equivalent (Models xs) (Models ys)

theorem equivalent_eq {W : Type} (g h : Claim W)
    (he : Equivalent g h) : g = h :=
  funext (fun w => propext (he w))

theorem equivalent_entailment {W : Type} (g h q : Claim W)
    (he : Equivalent g h) : Entails g q ↔ Entails h q :=
  ⟨fun hg w hw => hg w ((he w).mpr hw),
   fun hh w hw => hh w ((he w).mp hw)⟩

theorem singleton_models {W : Type} (p : Claim W) :
    Equivalent (Models [p]) p := by
  intro w
  exact ⟨fun h => h.1, fun h => ⟨h, True.intro⟩⟩

theorem canonical_content {W : Type} (xs : Presentation W) :
    SameContent xs [Models xs] := by
  intro w
  exact ⟨fun h => ⟨h, True.intro⟩, fun h => h.1⟩

theorem conjunction_same_content {W : Type} (p q : Claim W) :
    SameContent [p, q] [fun w => p w ∧ q w] := by
  intro w
  constructor
  · intro h
    exact ⟨⟨h.1, h.2.1⟩, True.intro⟩
  · intro h
    exact ⟨h.1.1, h.1.2, True.intro⟩

theorem repetition_same_content {W : Type} (p : Claim W) :
    SameContent [p, p] [p] := by
  intro w
  constructor
  · intro h
    exact ⟨h.1, True.intro⟩
  · intro h
    exact ⟨h.1, h.1, True.intro⟩

theorem permutation_same_content {W : Type} (p q : Claim W) :
    SameContent [p, q] [q, p] := by
  intro w
  exact ⟨fun h => ⟨h.2.1, h.1, True.intro⟩,
    fun h => ⟨h.2.1, h.1, True.intro⟩⟩

theorem redundant_consequence_same_content {W : Type}
    (xs : Presentation W) (p : Claim W)
    (hp : Entails (Models xs) p) : SameContent xs (p :: xs) :=
  fun w => ⟨fun h => ⟨hp w h, h⟩, fun h => h.2⟩

-- No invariant assignment can distinguish presentations solely because
-- of conjunction packaging, duplication or redundant consequences.
def Invariant {W B : Type} (F : Presentation W → B) : Prop :=
  ∀ xs ys, SameContent xs ys → F xs = F ys

theorem count_not_invariant (W : Type) :
    ¬ Invariant (fun xs : Presentation W => xs.length) := by
  intro h
  let p : Claim W := fun _ => True
  have he := h [p, p] [p] (repetition_same_content p)
  change (2 : Nat) = 1 at he
  exact (by decide : (2 : Nat) ≠ 1) he

theorem invariant_packaging {W B : Type} (F : Presentation W → B)
    (h : Invariant F) (p q : Claim W) :
    F [p, q] = F [fun w => p w ∧ q w] :=
  h _ _ (conjunction_same_content p q)

theorem invariant_redundancy {W B : Type} (F : Presentation W → B)
    (h : Invariant F) (xs : Presentation W) (p : Claim W)
    (hp : Entails (Models xs) p) :
    F xs = F (p :: xs) :=
  h _ _ (redundant_consequence_same_content xs p hp)

-- Exact factorization through semantic content, not through syntax.
theorem exact_factorization {W B : Type} (F : Presentation W → B) :
    Invariant F ↔ ∃ f : Claim W → B, ∀ xs, F xs = f (Models xs) := by
  constructor
  · intro h
    exact ⟨fun p => F [p], fun xs => h xs [Models xs] (canonical_content xs)⟩
  · rintro ⟨f, hf⟩ xs ys he
    exact (hf xs).trans ((congrArg f (equivalent_eq _ _ he)).trans (hf ys).symm)

theorem exact_singleton_test {W B : Type} (F : Presentation W → B) :
    Invariant F ↔ ∀ xs, F xs = F [Models xs] := by
  constructor
  · intro h xs
    exact h xs _ (canonical_content xs)
  · intro h
    exact (exact_factorization F).mpr ⟨fun p => F [p], h⟩

-- The illustrative semantic burden is relative to an evidence class.
def Burden {W : Type} (g e : Claim W) : Set (Claim W) :=
  {q | Entails g q ∧ ¬ Entails e q}

theorem burden_membership {W : Type} (g e q : Claim W) :
    q ∈ Burden g e ↔ Entails g q ∧ ¬ Entails e q := Iff.rfl

theorem burden_content_invariant {W : Type} (g h e : Claim W)
    (he : Equivalent g h) : Burden g e = Burden h e := by
  rw [equivalent_eq g h he]

theorem burden_evidence_invariant {W : Type} (g e f : Claim W)
    (he : Equivalent e f) : Burden g e = Burden g f := by
  rw [equivalent_eq e f he]

theorem presentation_burden_invariant {W : Type} (e : Claim W) :
    Invariant (fun xs => Burden (Models xs) e) :=
  fun xs ys he => burden_content_invariant (Models xs) (Models ys) e he

theorem burden_packaging {W : Type} (e p q : Claim W) :
    Burden (Models [p, q]) e =
    Burden (Models [fun w => p w ∧ q w]) e :=
  invariant_packaging (fun xs => Burden (Models xs) e)
    (presentation_burden_invariant e) p q

theorem support_refinement_shrinks {W : Type} (g e f : Claim W)
    (hf : Entails f e) : Burden g f ⊆ Burden g e := by
  intro q hq
  have h := (burden_membership g f q).mp hq
  exact (burden_membership g e q).mpr
    ⟨h.1, fun he => h.2 (fun w hw => he w (hf w hw))⟩

theorem self_supported_empty {W : Type} (g : Claim W) :
    Burden g g = ∅ := by
  ext q
  constructor
  · intro hq
    have h := (burden_membership g g q).mp hq
    exact (h.2 h.1).elim
  · intro hq
    change False at hq
    exact hq.elim

-- With a common evidence class weaker than both theories, equality of
-- their FULL unsupported-consequence sets recovers semantic equivalence.
-- This need not hold for a restricted catalogue of questions.
theorem exact_burden_recovery {W : Type} (g h e : Claim W)
    (hg : Entails g e) (hh : Entails h e) :
    Burden g e = Burden h e ↔ Equivalent g h := by
  constructor
  · intro hb
    classical
    have gh : Entails g h := by
      by_cases he : Entails e h
      · exact fun w hw => he w (hg w hw)
      · have hm : h ∈ Burden h e :=
          (burden_membership h e h).mpr ⟨fun _ hw => hw, he⟩
        rw [← hb] at hm
        exact ((burden_membership g e h).mp hm).1
    have hg' : Entails h g := by
      by_cases he : Entails e g
      · exact fun w hw => he w (hh w hw)
      · have hm : g ∈ Burden g e :=
          (burden_membership g e g).mpr ⟨fun _ hw => hw, he⟩
        rw [hb] at hm
        exact ((burden_membership h e g).mp hm).1
    exact fun w => ⟨gh w, hg' w⟩
  · exact fun he => burden_content_invariant g h e he

-- Same theory, two satisfiable evidence classes, different burdens.
def Target (w : Bool) : Prop := w = true
def WeakEvidence (_ : Bool) : Prop := True

theorem target_satisfiable : ∃ w, Target w :=
  ⟨true, rfl⟩

theorem weak_evidence_satisfiable : ∃ w, WeakEvidence w :=
  ⟨true, True.intro⟩

theorem weak_evidence_not_target : ¬ Entails WeakEvidence Target := by
  intro h
  have he := h false True.intro
  change false = true at he
  cases he

theorem target_unresolved : Target ∈ Burden Target WeakEvidence :=
  (burden_membership Target WeakEvidence Target).mpr
    ⟨fun _ h => h, weak_evidence_not_target⟩

theorem same_theory_different_evidence_burden :
    Burden Target WeakEvidence ≠ Burden Target Target := by
  intro h
  have hm := target_unresolved
  rw [h] at hm
  have hc := (burden_membership Target Target Target).mp hm
  exact hc.2 hc.1

-- Invariance does not fix a unique burden rule. Even on one fixed
-- interpretation class, both the empty rule and the semantic rule
-- satisfy invariance, yet they differ on a satisfiable example.
theorem invariant_rules_not_unique :
    ∃ F H : Presentation Bool → Set (Claim Bool),
      Invariant F ∧ Invariant H ∧ F ≠ H := by
  refine ⟨fun _ => ∅, fun xs => Burden (Models xs) WeakEvidence,
    fun _ _ _ => rfl, presentation_burden_invariant WeakEvidence, ?_⟩
  intro he
  have ht : Target ∈ Burden (Models [Target]) WeakEvidence := by
    apply (burden_membership (Models [Target]) WeakEvidence Target).mpr
    exact ⟨fun w hw => (singleton_models Target w).mp hw, weak_evidence_not_target⟩
  have hs := congrFun he [Target]
  rw [← hs] at ht
  change False at ht
  exact ht

end OIT.BurdenInvarianceAudit

#print axioms OIT.BurdenInvarianceAudit.equivalent_eq
#print axioms OIT.BurdenInvarianceAudit.equivalent_entailment
#print axioms OIT.BurdenInvarianceAudit.singleton_models
#print axioms OIT.BurdenInvarianceAudit.canonical_content
#print axioms OIT.BurdenInvarianceAudit.conjunction_same_content
#print axioms OIT.BurdenInvarianceAudit.repetition_same_content
#print axioms OIT.BurdenInvarianceAudit.permutation_same_content
#print axioms OIT.BurdenInvarianceAudit.redundant_consequence_same_content
#print axioms OIT.BurdenInvarianceAudit.count_not_invariant
#print axioms OIT.BurdenInvarianceAudit.invariant_packaging
#print axioms OIT.BurdenInvarianceAudit.invariant_redundancy
#print axioms OIT.BurdenInvarianceAudit.exact_factorization
#print axioms OIT.BurdenInvarianceAudit.exact_singleton_test
#print axioms OIT.BurdenInvarianceAudit.burden_membership
#print axioms OIT.BurdenInvarianceAudit.burden_content_invariant
#print axioms OIT.BurdenInvarianceAudit.burden_evidence_invariant
#print axioms OIT.BurdenInvarianceAudit.presentation_burden_invariant
#print axioms OIT.BurdenInvarianceAudit.burden_packaging
#print axioms OIT.BurdenInvarianceAudit.support_refinement_shrinks
#print axioms OIT.BurdenInvarianceAudit.self_supported_empty
#print axioms OIT.BurdenInvarianceAudit.exact_burden_recovery
#print axioms OIT.BurdenInvarianceAudit.target_satisfiable
#print axioms OIT.BurdenInvarianceAudit.weak_evidence_satisfiable
#print axioms OIT.BurdenInvarianceAudit.weak_evidence_not_target
#print axioms OIT.BurdenInvarianceAudit.target_unresolved
#print axioms OIT.BurdenInvarianceAudit.same_theory_different_evidence_burden
#print axioms OIT.BurdenInvarianceAudit.invariant_rules_not_unique
#eval Lean.versionString
