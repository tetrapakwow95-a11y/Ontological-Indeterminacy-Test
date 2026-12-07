import Mathlib

/-!
OIT — Minimal Methodology Audit (candidate).

Accepting a claim and certifying it as a deductive consequence of a
specified base are different acts. The only methodological condition
required for the global certificate test below is semantic soundness
of the certificate label. No axiom says that all rational acceptance
must be deductive, that all valid consequences must be certified, or
that an actual philosophical base is true.

The exact equivalence characterizes soundness by rejection of claims
with countermodels. This is a semantic condition, not an algorithm for
recognizing arbitrary first-order nonconsequences. The witness policy
based on a selected interpretation illustrates logical compatibility
with extra-deductive acceptance, not its epistemic justification.

Quantification over claims, labels and interpretation classes is in
Lean's metatheory, not the object language.
-/
namespace OIT.MinimalMethodologyAudit

abbrev Claim (W : Type) := W → Prop
abbrev Label (W : Type) := Claim W → Prop

def Entails {W : Type} (g q : Claim W) : Prop :=
  ∀ w, g w → q w

def Countermodel {W : Type} (g q : Claim W) : Prop :=
  ∃ w, g w ∧ ¬ q w

def Indeterminate {W : Type} (g q : Claim W) : Prop :=
  (∃ w, g w ∧ q w) ∧ Countermodel g q

def CertificateSound {W : Type} (g : Claim W) (c : Label W) : Prop :=
  ∀ q, c q → Entails g q

def RejectCountermodels {W : Type} (g : Claim W) (c : Label W) : Prop :=
  ∀ q, Countermodel g q → ¬ c q

def RejectIndeterminate {W : Type} (g : Claim W) (c : Label W) : Prop :=
  ∀ q, Indeterminate g q → ¬ c q ∧ ¬ c (fun w => ¬ q w)

def AcceptSound {W : Type} (g : Claim W) (a : Label W) : Prop :=
  ∀ q, a q → Entails g q

def CertificateComplete {W : Type} (g : Claim W) (c : Label W) : Prop :=
  ∀ q, Entails g q → c q

def Linked {W : Type} (a c : Label W) : Prop :=
  ∀ q, c q → a q

def Closed {W : Type} (a : Label W) : Prop :=
  ∀ q r, a q → Entails q r → a r

def Truths {W : Type} (a : Label W) : Prop :=
  ∀ q, (∀ w, q w) → a q

def ConjClosed {W : Type} (a : Label W) : Prop :=
  ∀ q r, a q → a r → a (fun w => q w ∧ r w)

def Consistent {W : Type} (a : Label W) : Prop :=
  ∀ q, ¬ (a q ∧ a (fun w => ¬ q w))

theorem countermodel_not_entails {W : Type} (g q : Claim W)
    (h : Countermodel g q) : ¬ Entails g q := by
  obtain ⟨w, hg, hn⟩ := h
  exact fun he => hn (he w hg)

theorem not_entails_countermodel {W : Type} (g q : Claim W)
    (h : ¬ Entails g q) : Countermodel g q := by
  classical
  by_contra hn
  apply h
  intro w hw
  by_contra hq
  exact hn ⟨w, hw, hq⟩

theorem exact_certificate_soundness {W : Type} (g : Claim W)
    (c : Label W) :
    CertificateSound g c ↔ RejectCountermodels g c := by
  constructor
  · intro hs q hm hc
    exact countermodel_not_entails g q hm (hs q hc)
  · intro hr q hc
    classical
    intro w hw
    by_contra hn
    exact hr q ⟨w, hw, hn⟩ hc

-- Local rejection requires only soundness of the label at the target
-- and its negation, not global restrictions on acceptance.
theorem local_certificate_boundary {W : Type} (g q : Claim W)
    (c : Label W) (hi : Indeterminate g q)
    (hp : c q → Entails g q)
    (hn : c (fun w => ¬ q w) → Entails g (fun w => ¬ q w)) :
    ¬ c q ∧ ¬ c (fun w => ¬ q w) := by
  obtain ⟨⟨w, hw, hq⟩, hm⟩ := hi
  exact ⟨fun hc => countermodel_not_entails g q hm (hp hc),
    fun hc => hn hc w hw hq⟩

theorem sound_rejects_indeterminate {W : Type} (g : Claim W)
    (c : Label W) (hs : CertificateSound g c) :
    RejectIndeterminate g c :=
  fun q hi => local_certificate_boundary g q c hi (hs q) (hs _)

theorem acceptance_unrestricted_by_certificate {W : Type}
    (g q : Claim W) (a c : Label W) (hs : CertificateSound g c)
    (hi : Indeterminate g q) (ha : a q) :
    a q ∧ ¬ c q :=
  ⟨ha, (sound_rejects_indeterminate g c hs q hi).1⟩

-- An exact semantic certificate label is one possible policy, not
-- a decision procedure for it.
def ExactCertificate {W : Type} (g : Claim W) : Label W :=
  fun q => Entails g q

theorem exact_label_sound {W : Type} (g : Claim W) :
    CertificateSound g (ExactCertificate g) :=
  fun _ h => h

theorem exact_label_complete {W : Type} (g : Claim W) :
    CertificateComplete g (ExactCertificate g) :=
  fun _ h => h

theorem sound_complete_label_unique {W : Type} (g : Claim W)
    (c : Label W) (hs : CertificateSound g c)
    (hc : CertificateComplete g c) : c = ExactCertificate g := by
  funext q
  exact propext ⟨hs q, hc q⟩

def EmptyLabel {W : Type} : Label W := fun _ => False

theorem empty_label_sound {W : Type} (g : Claim W) :
    CertificateSound g (EmptyLabel : Label W) :=
  fun _ h => h.elim

theorem empty_label_not_complete {W : Type} (g : Claim W) :
    ¬ CertificateComplete g (EmptyLabel : Label W) := by
  intro h
  exact h (fun _ => True) (fun _ _ => True.intro)

-- A weaker global demand, rejection of only two-sided indeterminate
-- claims, does not rule out false certification of a refuted claim.
def DecidedLabel {W : Type} (g : Claim W) : Label W :=
  fun q => Entails g q ∨ Entails g (fun w => ¬ q w)

theorem decided_rejects_indeterminate {W : Type} (g : Claim W) :
    RejectIndeterminate g (DecidedLabel g) := by
  intro q hi
  obtain ⟨⟨w, hw, hq⟩, ⟨v, hv, hn⟩⟩ := hi
  constructor
  · intro h
    rcases h with h | h
    · exact hn (h v hv)
    · exact h w hw hq
  · intro h
    rcases h with h | h
    · exact h w hw hq
    · exact h v hv hn

theorem decided_not_sound {W : Type} (g : Claim W)
    (he : ∃ w, g w) : ¬ CertificateSound g (DecidedLabel g) := by
  intro hs
  have hc : DecidedLabel g (fun _ => False) :=
    Or.inr (fun _ _ h => h)
  obtain ⟨w, hw⟩ := he
  exact hs (fun _ => False) hc w hw

-- A selected model yields a consistent, consequence-closed acceptance
-- policy which accepts every logical truth and all certified claims.
def AtWorld {W : Type} (w : W) : Label W := fun q => q w

theorem selected_closed {W : Type} (w : W) : Closed (AtWorld w) :=
  fun _ _ h hr => hr w h

theorem selected_truths {W : Type} (w : W) : Truths (AtWorld w) :=
  fun _ h => h w

theorem selected_conj_closed {W : Type} (w : W) :
    ConjClosed (AtWorld w) :=
  fun _ _ h k => ⟨h, k⟩

theorem selected_consistent {W : Type} (w : W) : Consistent (AtWorld w) :=
  fun _ h => h.2 h.1

theorem selected_linked {W : Type} (g : Claim W) (w : W)
    (hw : g w) (c : Label W) (hs : CertificateSound g c) :
    Linked (AtWorld w) c :=
  fun q hc => hs q hc w hw

theorem selected_acceptance_not_sound {W : Type} (g q : Claim W)
    (w : W) (hq : q w) (hm : Countermodel g q) :
    ¬ AcceptSound g (AtWorld w) :=
  fun hs => countermodel_not_entails g q hm (hs q hq)

theorem selected_policy_separation {W : Type} (g q : Claim W)
    (hi : Indeterminate g q) :
    ∃ a c : Label W, CertificateSound g c ∧ CertificateComplete g c ∧
      Linked a c ∧ Closed a ∧ Truths a ∧ ConjClosed a ∧ Consistent a ∧
      a q ∧ ¬ c q ∧ ¬ AcceptSound g a := by
  obtain ⟨⟨w, hw, hq⟩, hm⟩ := hi
  exact ⟨AtWorld w, ExactCertificate g, exact_label_sound g,
    exact_label_complete g, selected_linked g w hw _ (exact_label_sound g),
    selected_closed w, selected_truths w, selected_conj_closed w,
    selected_consistent w, hq, countermodel_not_entails g q hm,
    selected_acceptance_not_sound g q w hq hm⟩

-- Symmetric extra-deductive acceptance is possible, without changing
-- the formal certification status of either side.
theorem two_acceptance_policies {W : Type} (g q : Claim W)
    (hi : Indeterminate g q) :
    ∃ a b c : Label W, CertificateSound g c ∧
      Linked a c ∧ Linked b c ∧ Consistent a ∧ Consistent b ∧
      a q ∧ b (fun w => ¬ q w) ∧ ¬ c q ∧ ¬ c (fun w => ¬ q w) := by
  obtain ⟨⟨w, hw, hq⟩, ⟨v, hv, hn⟩⟩ := hi
  exact ⟨AtWorld w, AtWorld v, ExactCertificate g, exact_label_sound g,
    selected_linked g w hw _ (exact_label_sound g),
    selected_linked g v hv _ (exact_label_sound g),
    selected_consistent w, selected_consistent v, hq, hn,
    fun he => hn (he v hv), fun he => he w hw hq⟩

def Joint {W : Type} (g b : Claim W) : Claim W :=
  fun w => g w ∧ b w

-- The bridge obstruction is about certificates relative to the OLD
-- base, even when a bridge is accepted on another basis.
theorem sufficient_bridge_not_certified {W : Type} (g b q : Claim W)
    (c : Label W) (hs : CertificateSound g c)
    (hb : Entails (Joint g b) q) (hm : Countermodel g q) :
    ¬ c b := by
  intro hc
  obtain ⟨w, hw, hn⟩ := hm
  exact hn (hb w ⟨hw, hs b hc w hw⟩)

theorem accepted_bridge_still_not_certified {W : Type}
    (g b q : Claim W) (a c : Label W) (hs : CertificateSound g c)
    (hb : Entails (Joint g b) q) (hm : Countermodel g q) (ha : a b) :
    a b ∧ ¬ c b :=
  ⟨ha, sufficient_bridge_not_certified g b q c hs hb hm⟩

-- A concrete nonvacuous example with two interpretations.
def Base (_ : Bool) : Prop := True
def Target (w : Bool) : Prop := w = true

theorem concrete_indeterminate : Indeterminate Base Target :=
  ⟨⟨true, True.intro, rfl⟩,
    ⟨false, True.intro, by change (false : Bool) ≠ true; decide⟩⟩

theorem concrete_acceptance_certification_gap :
    AtWorld true Target ∧ ¬ ExactCertificate Base Target ∧
    Consistent (AtWorld true) ∧ Linked (AtWorld true) (ExactCertificate Base) :=
  ⟨rfl, countermodel_not_entails Base Target concrete_indeterminate.2,
    selected_consistent true,
    selected_linked Base true True.intro _ (exact_label_sound Base)⟩

theorem concrete_weak_guard_insufficient :
    RejectIndeterminate Base (DecidedLabel Base) ∧
      ¬ CertificateSound Base (DecidedLabel Base) :=
  ⟨decided_rejects_indeterminate Base, decided_not_sound Base ⟨true, True.intro⟩⟩

-- Satisfiability of the base matters: a sound certificate label can
-- certify every claim relative to an empty interpretation class.
theorem empty_base_all_consequences {W : Type} (g : Claim W)
    (he : ¬ ∃ w, g w) : ∀ q, ExactCertificate g q :=
  fun q w hw => (he ⟨w, hw⟩).elim

end OIT.MinimalMethodologyAudit

#print axioms OIT.MinimalMethodologyAudit.countermodel_not_entails
#print axioms OIT.MinimalMethodologyAudit.not_entails_countermodel
#print axioms OIT.MinimalMethodologyAudit.exact_certificate_soundness
#print axioms OIT.MinimalMethodologyAudit.local_certificate_boundary
#print axioms OIT.MinimalMethodologyAudit.sound_rejects_indeterminate
#print axioms OIT.MinimalMethodologyAudit.acceptance_unrestricted_by_certificate
#print axioms OIT.MinimalMethodologyAudit.exact_label_sound
#print axioms OIT.MinimalMethodologyAudit.exact_label_complete
#print axioms OIT.MinimalMethodologyAudit.sound_complete_label_unique
#print axioms OIT.MinimalMethodologyAudit.empty_label_sound
#print axioms OIT.MinimalMethodologyAudit.empty_label_not_complete
#print axioms OIT.MinimalMethodologyAudit.decided_rejects_indeterminate
#print axioms OIT.MinimalMethodologyAudit.decided_not_sound
#print axioms OIT.MinimalMethodologyAudit.selected_closed
#print axioms OIT.MinimalMethodologyAudit.selected_truths
#print axioms OIT.MinimalMethodologyAudit.selected_conj_closed
#print axioms OIT.MinimalMethodologyAudit.selected_consistent
#print axioms OIT.MinimalMethodologyAudit.selected_linked
#print axioms OIT.MinimalMethodologyAudit.selected_acceptance_not_sound
#print axioms OIT.MinimalMethodologyAudit.selected_policy_separation
#print axioms OIT.MinimalMethodologyAudit.two_acceptance_policies
#print axioms OIT.MinimalMethodologyAudit.sufficient_bridge_not_certified
#print axioms OIT.MinimalMethodologyAudit.accepted_bridge_still_not_certified
#print axioms OIT.MinimalMethodologyAudit.concrete_indeterminate
#print axioms OIT.MinimalMethodologyAudit.concrete_acceptance_certification_gap
#print axioms OIT.MinimalMethodologyAudit.concrete_weak_guard_insufficient
#print axioms OIT.MinimalMethodologyAudit.empty_base_all_consequences
#eval Lean.versionString
