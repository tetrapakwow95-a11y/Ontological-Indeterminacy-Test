import Mathlib

/-!
OIT — Self Application Audit (candidate).

This module applies the same semantic independence test to a specified
methodological question: is deductive consequence from a designated
base sufficient for acceptance, or merely necessary?

An acceptance policy is a metatheoretic predicate on semantic claims.
Soundness here means accepting only consequences of the base. This is
a stipulated constraint, not a proof that all legitimate epistemologies
must be deductive. Completeness of a policy is NOT completeness of
first-order logic or of Lean.

A permissive deductive policy and a more restrictive policy both satisfy
soundness, consequence closure and acceptance of logical truths. The
restrictive policy additionally requires consequence from a separate
designated class. That class is not thereby independently justified.

The resulting meta-level independence concerns this explicit policy
class, not every possible account of OIT's epistemological justification.
Object-level countermodels remain valid across these policies. No
self-referential truth predicate or claim of absolute self-justification
is introduced. All higher-type quantification is in Lean's metatheory.
-/
namespace OIT.SelfApplicationAudit

abbrev Claim (W : Type) := W → Prop
abbrev Policy (W : Type) := Claim W → Prop

def Entails {W : Type} (g q : Claim W) : Prop :=
  ∀ w, g w → q w

def Indeterminate {W : Type} (g q : Claim W) : Prop :=
  (∃ w, g w ∧ q w) ∧ (∃ w, g w ∧ ¬ q w)

def Sound {W : Type} (g : Claim W) (p : Policy W) : Prop :=
  ∀ q, p q → Entails g q

def Complete {W : Type} (g : Claim W) (p : Policy W) : Prop :=
  ∀ q, Entails g q → p q

def Closed {W : Type} (p : Policy W) : Prop :=
  ∀ q r, p q → Entails q r → p r

def Truthful {W : Type} (p : Policy W) : Prop :=
  ∀ q, (∀ w, q w) → p q

def ConjClosed {W : Type} (p : Policy W) : Prop :=
  ∀ q r, p q → p r → p (fun w => q w ∧ r w)

def Admissible {W : Type} (g : Claim W) (p : Policy W) : Prop :=
  Sound g p ∧ Closed p ∧ Truthful p ∧ ConjClosed p

def Deductive {W : Type} (g : Claim W) : Policy W :=
  fun q => Entails g q

def Restrictive {W : Type} (g e : Claim W) : Policy W :=
  fun q => Entails g q ∧ Entails e q

theorem entails_refl {W : Type} (g : Claim W) : Entails g g :=
  fun _ h => h

theorem entails_trans {W : Type} (g q r : Claim W)
    (hq : Entails g q) (hr : Entails q r) : Entails g r :=
  fun w hw => hr w (hq w hw)

theorem indeterminate_nonconsequence {W : Type} (g q : Claim W)
    (h : Indeterminate g q) :
    ¬ Entails g q ∧ ¬ Entails g (fun w => ¬ q w) := by
  obtain ⟨⟨a, ha, hqa⟩, ⟨b, hb, hqb⟩⟩ := h
  exact ⟨fun hp => hqb (hp b hb), fun hn => hn a ha hqa⟩

theorem exact_indeterminacy {W : Type} (g q : Claim W) :
    Indeterminate g q ↔
      (¬ Entails g q ∧ ¬ Entails g (fun w => ¬ q w)) := by
  constructor
  · exact indeterminate_nonconsequence g q
  · intro h
    classical
    constructor
    · by_contra hn
      apply h.2
      intro w hw hq
      exact hn ⟨w, hw, hq⟩
    · by_contra hn
      apply h.1
      intro w hw
      by_contra hq
      exact hn ⟨w, hw, hq⟩

theorem sound_withholds_indeterminate {W : Type} (g q : Claim W)
    (p : Policy W) (hs : Sound g p) (hi : Indeterminate g q) :
    ¬ p q ∧ ¬ p (fun w => ¬ q w) := by
  have h := indeterminate_nonconsequence g q hi
  exact ⟨fun hp => h.1 (hs q hp), fun hp => h.2 (hs _ hp)⟩

-- All the stipulated policies accept all valid claims, and acceptance
-- is closed under consequence and conjunction.
theorem deductive_admissible {W : Type} (g : Claim W) :
    Admissible g (Deductive g) :=
  ⟨fun _ h => h,
    fun q r hq hr => entails_trans g q r hq hr,
    fun q h w _ => h w,
    fun q r hq hr w hw => ⟨hq w hw, hr w hw⟩⟩

theorem deductive_complete {W : Type} (g : Claim W) :
    Complete g (Deductive g) :=
  fun _ h => h

theorem restrictive_admissible {W : Type} (g e : Claim W) :
    Admissible g (Restrictive g e) :=
  ⟨fun _ h => h.1,
    fun q r hq hr => ⟨entails_trans g q r hq.1 hr,
      entails_trans e q r hq.2 hr⟩,
    fun q h => ⟨fun w _ => h w, fun w _ => h w⟩,
    fun q r hq hr => ⟨fun w hw => ⟨hq.1 w hw, hr.1 w hw⟩,
      fun w hw => ⟨hq.2 w hw, hr.2 w hw⟩⟩⟩

theorem restrictive_subset {W : Type} (g e : Claim W) (q : Claim W) :
    Restrictive g e q → Deductive g q :=
  fun h => h.1

theorem exact_restrictive_completeness {W : Type} (g e : Claim W) :
    Complete g (Restrictive g e) ↔ Entails e g := by
  constructor
  · intro h
    exact (h g (entails_refl g)).2
  · intro he q hq
    exact ⟨hq, entails_trans e g q he hq⟩

theorem restrictive_not_complete {W : Type} (g e : Claim W)
    (h : ¬ Entails e g) : ¬ Complete g (Restrictive g e) :=
  fun hc => h ((exact_restrictive_completeness g e).mp hc)

theorem exact_policy_equality {W : Type} (g e : Claim W) :
    Restrictive g e = Deductive g ↔ Entails e g := by
  constructor
  · intro h
    apply (exact_restrictive_completeness g e).mp
    rw [h]
    exact deductive_complete g
  · intro he
    funext q
    apply propext
    exact ⟨fun h => h.1,
      fun h => ⟨h, entails_trans e g q he h⟩⟩

-- Requiring soundness AND completeness does determine a unique policy.
-- It does not follow from the weaker admissibility conditions.
theorem sound_complete_unique {W : Type} (g : Claim W) (p : Policy W)
    (hs : Sound g p) (hc : Complete g p) :
    p = Deductive g := by
  funext q
  apply propext
  exact ⟨hs q, hc q⟩

theorem admissible_complete_iff {W : Type} (g : Claim W)
    (p : Policy W) (ha : Admissible g p) :
    Complete g p ↔ p = Deductive g := by
  constructor
  · exact sound_complete_unique g p ha.1
  · intro h
    rw [h]
    exact deductive_complete g

-- The same OIT independence test, now with policies as interpretations.
theorem meta_indeterminacy {W : Type} (g e : Claim W)
    (he : ¬ Entails e g) :
    Indeterminate (Admissible g) (Complete g) :=
  ⟨⟨Deductive g, deductive_admissible g, deductive_complete g⟩,
    ⟨Restrictive g e, restrictive_admissible g e,
      restrictive_not_complete g e he⟩⟩

theorem meta_nonconsequence {W : Type} (g e : Claim W)
    (he : ¬ Entails e g) :
    ¬ Entails (Admissible g) (Complete g) ∧
    ¬ Entails (Admissible g) (fun p => ¬ Complete g p) :=
  indeterminate_nonconsequence _ _ (meta_indeterminacy g e he)

-- A policy-independent formal certificate is retained even when the
-- meta-level question about completeness remains indeterminate.
def MetaBase {W : Type} (g q : Claim W) (p : Policy W) : Prop :=
  Admissible g p ∧ Indeterminate g q

theorem self_application {W : Type} (g e q : Claim W)
    (he : ¬ Entails e g) (hi : Indeterminate g q) :
    Indeterminate (MetaBase g q) (Complete g) :=
  ⟨⟨Deductive g, ⟨deductive_admissible g, hi⟩, deductive_complete g⟩,
    ⟨Restrictive g e, ⟨restrictive_admissible g e, hi⟩,
      restrictive_not_complete g e he⟩⟩

theorem meta_base_preserves_certificate {W : Type} (g q : Claim W) :
    Entails (MetaBase g q) (fun _ => Indeterminate g q) :=
  fun _ h => h.2

theorem self_application_jointly_satisfiable {W : Type} (g e q : Claim W)
    (he : ¬ Entails e g) (hi : Indeterminate g q) :
    (∃ p, MetaBase g q p ∧ Complete g p) ∧
    (∃ p, MetaBase g q p ∧ ¬ Complete g p) :=
  self_application g e q he hi

theorem uniform_withholding {W : Type} (g q : Claim W)
    (hi : Indeterminate g q) :
    ∀ p, Admissible g p → ¬ p q ∧ ¬ p (fun w => ¬ q w) :=
  fun p ha => sound_withholds_indeterminate g q p ha.1 hi

theorem uniform_withholding_without_meta_uniqueness {W : Type}
    (g e q : Claim W) (he : ¬ Entails e g) (hi : Indeterminate g q) :
    Indeterminate (MetaBase g q) (Complete g) ∧
    (∀ p, Admissible g p → ¬ p q ∧ ¬ p (fun w => ¬ q w)) :=
  ⟨self_application g e q he hi, uniform_withholding g q hi⟩

-- Acceptance policy does not change the fixed semantic consequence
-- relation. A new base is a different matter.
def Joint {W : Type} (g b : Claim W) : Claim W :=
  fun w => g w ∧ b w

theorem strengthen_target_decides {W : Type} (g q : Claim W) :
    Entails (Joint g q) q :=
  fun _ h => h.2

theorem strengthen_target_live {W : Type} (g q : Claim W)
    (hi : Indeterminate g q) : ∃ w, Joint g q w :=
  hi.1

theorem strengthen_target_not_indeterminate {W : Type} (g q : Claim W) :
    ¬ Indeterminate (Joint g q) q := by
  intro hi
  exact (indeterminate_nonconsequence (Joint g q) q hi).1
    (strengthen_target_decides g q)

-- Nontrivial concrete case: both object alternatives exist, but
-- the base itself is not entailed by the weaker designated evidence.
abbrev World := Bool × Bool

def Base (w : World) : Prop := w.1 = true
def Target (w : World) : Prop := w.2 = true
def Evidence (_ : World) : Prop := True

theorem object_indeterminate : Indeterminate Base Target :=
  ⟨⟨(true, true), rfl, rfl⟩,
    ⟨(true, false), rfl, by change (false : Bool) ≠ true; decide⟩⟩

theorem base_not_evidence_consequence : ¬ Entails Evidence Base := by
  intro h
  have he := h (false, false) True.intro
  change false = true at he
  cases he

theorem evidence_and_base_satisfiable :
    (∃ w, Evidence w) ∧ (∃ w, Base w) :=
  ⟨⟨(false, false), True.intro⟩, ⟨(true, true), rfl⟩⟩

theorem concrete_self_application :
    Indeterminate (MetaBase Base Target) (Complete Base) :=
  self_application Base Evidence Target base_not_evidence_consequence
    object_indeterminate

theorem concrete_policy_difference :
    Deductive Base Base ∧ ¬ Restrictive Base Evidence Base :=
  ⟨entails_refl Base, fun h => base_not_evidence_consequence h.2⟩

theorem concrete_agreement_on_object_target :
    (¬ Deductive Base Target ∧ ¬ Deductive Base (fun w => ¬ Target w)) ∧
    (¬ Restrictive Base Evidence Target ∧
      ¬ Restrictive Base Evidence (fun w => ¬ Target w)) :=
  ⟨uniform_withholding Base Target object_indeterminate
      (Deductive Base) (deductive_admissible Base),
    uniform_withholding Base Target object_indeterminate
      (Restrictive Base Evidence) (restrictive_admissible Base Evidence)⟩

theorem concrete_meta_not_inconsistent :
    ¬ Entails (MetaBase Base Target) (fun _ => False) := by
  intro h
  obtain ⟨p, hp, _⟩ := concrete_self_application.1
  exact h p hp

-- No claim that the designated evidence or the admissibility axioms
-- have an ultimate justification. The self-audit identifies exactly
-- the extra acceptance condition that decides the meta-level question.

end OIT.SelfApplicationAudit

#print axioms OIT.SelfApplicationAudit.entails_refl
#print axioms OIT.SelfApplicationAudit.entails_trans
#print axioms OIT.SelfApplicationAudit.indeterminate_nonconsequence
#print axioms OIT.SelfApplicationAudit.exact_indeterminacy
#print axioms OIT.SelfApplicationAudit.sound_withholds_indeterminate
#print axioms OIT.SelfApplicationAudit.deductive_admissible
#print axioms OIT.SelfApplicationAudit.deductive_complete
#print axioms OIT.SelfApplicationAudit.restrictive_admissible
#print axioms OIT.SelfApplicationAudit.restrictive_subset
#print axioms OIT.SelfApplicationAudit.exact_restrictive_completeness
#print axioms OIT.SelfApplicationAudit.restrictive_not_complete
#print axioms OIT.SelfApplicationAudit.exact_policy_equality
#print axioms OIT.SelfApplicationAudit.sound_complete_unique
#print axioms OIT.SelfApplicationAudit.admissible_complete_iff
#print axioms OIT.SelfApplicationAudit.meta_indeterminacy
#print axioms OIT.SelfApplicationAudit.meta_nonconsequence
#print axioms OIT.SelfApplicationAudit.self_application
#print axioms OIT.SelfApplicationAudit.meta_base_preserves_certificate
#print axioms OIT.SelfApplicationAudit.self_application_jointly_satisfiable
#print axioms OIT.SelfApplicationAudit.uniform_withholding
#print axioms OIT.SelfApplicationAudit.uniform_withholding_without_meta_uniqueness
#print axioms OIT.SelfApplicationAudit.strengthen_target_decides
#print axioms OIT.SelfApplicationAudit.strengthen_target_live
#print axioms OIT.SelfApplicationAudit.strengthen_target_not_indeterminate
#print axioms OIT.SelfApplicationAudit.object_indeterminate
#print axioms OIT.SelfApplicationAudit.base_not_evidence_consequence
#print axioms OIT.SelfApplicationAudit.evidence_and_base_satisfiable
#print axioms OIT.SelfApplicationAudit.concrete_self_application
#print axioms OIT.SelfApplicationAudit.concrete_policy_difference
#print axioms OIT.SelfApplicationAudit.concrete_agreement_on_object_target
#print axioms OIT.SelfApplicationAudit.concrete_meta_not_inconsistent
#eval Lean.versionString
