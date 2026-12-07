import Mathlib

/-!
OIT — Dialectical Commitment and Countermodel Survival Audit.
A challenge to the adequacy of a base or interpretation is not a denial
of semantic soundness. The audit isolates the explicit commitments that
cannot jointly hold, and identifies exactly what a sound revision must
exclude. No claim about psychological sincerity or epistemic rationality
is formalized. Predicates over interpretations are metatheoretic.
-/
namespace OIT.DialecticalCommitmentAudit

abbrev Claim (W : Type) := W → Prop
abbrev Label (W : Type) := Claim W → Prop

def Entails {W : Type} (g q : Claim W) : Prop :=
  ∀ w, g w → q w

def Sound {W : Type} (g : Claim W) (c : Label W) : Prop :=
  ∀ q, c q → Entails g q

def Counter {W : Type} (g q : Claim W) (w : W) : Prop :=
  g w ∧ ¬ q w

def ViolatingCertificate {W : Type} (g : Claim W) (c : Label W) : Prop :=
  ∃ q w, c q ∧ Counter g q w

def Live {W : Type} (g : Claim W) : Prop := ∃ w, g w

def Refines {W : Type} (old new : Claim W) : Prop :=
  ∀ w, new w → old w

def AgreeOn {W : Type} (g q r : Claim W) : Prop :=
  ∀ w, g w → (q w ↔ r w)

def Eliminates {W : Type} (g q new : Claim W) : Prop :=
  ∀ w, Counter g q w → ¬ new w

theorem explicit_commitments_incompatible {W : Type}
    (g q : Claim W) (c : Label W) (w : W)
    (hs : Sound g c) (hc : c q) (hm : Counter g q w) : False :=
  hm.2 (hs q hc w hm.1)

theorem local_commitments_incompatible {W : Type}
    (g q : Claim W) (c : Label W) (w : W)
    (hs : c q → Entails g q) (hc : c q) (hm : Counter g q w) : False :=
  hm.2 (hs hc w hm.1)

theorem violation_implies_unsound {W : Type}
    (g : Claim W) (c : Label W) (hv : ViolatingCertificate g c) :
    ¬ Sound g c := by
  intro hs
  obtain ⟨q, w, hc, hm⟩ := hv
  exact explicit_commitments_incompatible g q c w hs hc hm

theorem unsound_implies_violation {W : Type}
    (g : Claim W) (c : Label W) (hn : ¬ Sound g c) :
    ViolatingCertificate g c := by
  classical
  by_contra hv
  apply hn
  intro q hc w hw
  by_contra hq
  exact hv ⟨q, w, hc, hw, hq⟩

theorem exact_failure_witness {W : Type}
    (g : Claim W) (c : Label W) :
    (¬ Sound g c) ↔ ViolatingCertificate g c :=
  ⟨unsound_implies_violation g c, violation_implies_unsound g c⟩

theorem survival_blocks_any_sound_label {W : Type}
    (g q : Claim W) (w : W) (hm : Counter g q w) :
    ∀ c : Label W, Sound g c → ¬ c q :=
  fun c hs hc => explicit_commitments_incompatible g q c w hs hc hm

-- Even changing the base, target and certification policy cannot rescue
-- a certificate if the original witness is still admitted and falsifies
-- the revised target.
theorem witness_survival_under_revision {W : Type}
    (new r : Claim W) (d : Label W) (w : W)
    (hs : Sound new d) (hw : new w) (hr : ¬ r w) :
    ¬ d r :=
  fun hd => hr (hs r hd w hw)

theorem certified_revision_requires_change {W : Type}
    (new r : Claim W) (d : Label W) (w : W)
    (hs : Sound new d) (hd : d r) : ¬ new w ∨ r w := by
  classical
  by_cases hw : new w
  · exact Or.inr (hs r hd w hw)
  · exact Or.inl hw

theorem unchanged_target_requires_exclusion {W : Type}
    (g q new : Claim W) (d : Label W) (hs : Sound new d)
    (hd : d q) : Eliminates g q new :=
  fun w hm hw => hm.2 (hs q hd w hw)

theorem target_agreement_preserves_counter {W : Type}
    (g q r : Claim W) (w : W) (ha : AgreeOn g q r)
    (hm : Counter g q w) : Counter g r w :=
  ⟨hm.1, fun hr => hm.2 ((ha w hm.1).mpr hr)⟩

theorem mere_relabeling_cannot_rescue {W : Type}
    (g q r : Claim W) (c : Label W) (w : W)
    (ha : AgreeOn g q r) (hm : Counter g q w)
    (hs : Sound g c) : ¬ c r :=
  survival_blocks_any_sound_label g r w
    (target_agreement_preserves_counter g q r w ha hm) c hs

theorem weakening_preserves_counter {W : Type}
    (g weak q : Claim W) (w : W) (h : Refines weak g)
    (hm : Counter g q w) : Counter weak q w :=
  ⟨h w hm.1, hm.2⟩

theorem exact_refinement_condition {W : Type}
    (g q new : Claim W) (h : Refines g new) :
    Entails new q ↔ Eliminates g q new := by
  constructor
  · intro he w hm hw
    exact hm.2 (he w hw)
  · intro hx w hw
    classical
    by_contra hn
    exact hx w ⟨h w hw, hn⟩ hw

def Exact {W : Type} (g : Claim W) : Label W := fun q => Entails g q

theorem exact_sound {W : Type} (g : Claim W) : Sound g (Exact g) :=
  fun _ h => h

theorem possible_sound_certification {W : Type}
    (g q new : Claim W) (h : Refines g new) :
    (∃ c : Label W, Sound new c ∧ c q) ↔ Eliminates g q new := by
  constructor
  · rintro ⟨c, hs, hc⟩
    exact unchanged_target_requires_exclusion g q new c hs hc
  · intro hx
    exact ⟨Exact new, exact_sound new, (exact_refinement_condition g q new h).mpr hx⟩

-- Conjoining the desired conclusion always supplies a sufficient
-- refinement; this by itself provides no independent warrant for it.
def AddTarget {W : Type} (g q : Claim W) : Claim W :=
  fun w => g w ∧ q w

theorem target_refines {W : Type} (g q : Claim W) :
    Refines g (AddTarget g q) := fun _ h => h.1

theorem target_refinement_entails {W : Type} (g q : Claim W) :
    Entails (AddTarget g q) q := fun _ h => h.2

theorem target_refinement_live {W : Type} (g q : Claim W)
    (hp : ∃ w, g w ∧ q w) : Live (AddTarget g q) := hp

theorem target_not_old_consequence {W : Type}
    (g q : Claim W) (w : W) (hm : Counter g q w) :
    ¬ Entails g q := fun he => hm.2 (he w hm.1)

-- A critic may decline to certify anything without violating soundness.
def Withhold {W : Type} : Label W := fun _ => False

theorem withholding_sound {W : Type} (g : Claim W) :
    Sound g (Withhold : Label W) := fun _ h => h.elim

theorem withholding_not_complete {W : Type} (g : Claim W) :
    ∃ q : Claim W, Entails g q ∧ ¬ (Withhold : Label W) q :=
  ⟨fun _ => True, fun _ _ => True.intro, fun h => h⟩

-- Concrete live revision: it changes the admitted models rather than
-- disproving the original countermodel.
def Base (_ : Bool) : Prop := True
def Target (w : Bool) : Prop := w = true

theorem old_counter : Counter Base Target false :=
  ⟨True.intro, by change (false : Bool) ≠ true; decide⟩

theorem live_revision_with_old_counter :
    Counter Base Target false ∧
    Refines Base (AddTarget Base Target) ∧
    Live (AddTarget Base Target) ∧
    Sound (AddTarget Base Target) (Exact (AddTarget Base Target)) ∧
    Exact (AddTarget Base Target) Target ∧
    ¬ Exact Base Target := by
  exact ⟨old_counter, target_refines Base Target,
    ⟨true, True.intro, rfl⟩, exact_sound _,
    target_refinement_entails Base Target,
    target_not_old_consequence Base Target false old_counter⟩

end OIT.DialecticalCommitmentAudit

#print axioms OIT.DialecticalCommitmentAudit.explicit_commitments_incompatible
#print axioms OIT.DialecticalCommitmentAudit.local_commitments_incompatible
#print axioms OIT.DialecticalCommitmentAudit.violation_implies_unsound
#print axioms OIT.DialecticalCommitmentAudit.unsound_implies_violation
#print axioms OIT.DialecticalCommitmentAudit.exact_failure_witness
#print axioms OIT.DialecticalCommitmentAudit.survival_blocks_any_sound_label
#print axioms OIT.DialecticalCommitmentAudit.witness_survival_under_revision
#print axioms OIT.DialecticalCommitmentAudit.certified_revision_requires_change
#print axioms OIT.DialecticalCommitmentAudit.unchanged_target_requires_exclusion
#print axioms OIT.DialecticalCommitmentAudit.target_agreement_preserves_counter
#print axioms OIT.DialecticalCommitmentAudit.mere_relabeling_cannot_rescue
#print axioms OIT.DialecticalCommitmentAudit.weakening_preserves_counter
#print axioms OIT.DialecticalCommitmentAudit.exact_refinement_condition
#print axioms OIT.DialecticalCommitmentAudit.exact_sound
#print axioms OIT.DialecticalCommitmentAudit.possible_sound_certification
#print axioms OIT.DialecticalCommitmentAudit.target_refines
#print axioms OIT.DialecticalCommitmentAudit.target_refinement_entails
#print axioms OIT.DialecticalCommitmentAudit.target_refinement_live
#print axioms OIT.DialecticalCommitmentAudit.target_not_old_consequence
#print axioms OIT.DialecticalCommitmentAudit.withholding_sound
#print axioms OIT.DialecticalCommitmentAudit.withholding_not_complete
#print axioms OIT.DialecticalCommitmentAudit.old_counter
#print axioms OIT.DialecticalCommitmentAudit.live_revision_with_old_counter
#eval Lean.versionString
