import Mathlib

/-!
OIT — Gel Explanatory Advantage Audit (candidate).
Source motivation: Gel, How many and why? Religious Studies 58 (2022),
846–856, DOI 10.1017/S0034412521000482; Gel, There can be only one,
Religious Studies 59 (2023), 836–851, DOI 10.1017/S0034412522000713;
Schmid, Naturalism, classical theism, and first causes, Religious Studies
59 (2023), 63–77, DOI 10.1017/S0034412522000051.

This is a standalone metatheoretic audit, not a formalization of all of
Gel's arguments or of Oppy's naturalism. Model-index quantification is
metatheoretic; the concrete first-cause predicates use first-order
quantification with identity. Support below means entailment from a
designated evidence class, not causal explanation or epistemic warrant.
The cost scheme is explicitly conditional and illustrative: no claim
that all premises have equal explanatory cost or that a worldview's
actual comparative merit is captured by counting unresolved obligations.
-/

namespace OIT.GelExplanatoryAdvantageAudit

abbrev Claim (W : Type) := W → Prop

def Entails {W : Type} (G P : Claim W) : Prop :=
  ∀ w, G w → P w

def Satisfiable {W : Type} (G : Claim W) : Prop :=
  ∃ w, G w

def Refine {W : Type} (G D : Claim W) : Claim W :=
  fun w => G w ∧ D w

def Indeterminate {W : Type} (G U : Claim W) : Prop :=
  (∃ w, G w ∧ U w) ∧ (∃ w, G w ∧ ¬ U w)

def Bridge {W : Type} (G D U : Claim W) : Prop :=
  Entails (Refine G D) U

def NewCommitment {W : Type} (G D : Claim W) : Prop :=
  ¬ Entails G D

theorem bridge_composition {W : Type} (G D U : Claim W)
    (hd : Entails G D) (hb : Bridge G D U) : Entails G U :=
  fun w hw => hb w ⟨hw, hd w hw⟩

theorem countermodel_excludes_bridge {W : Type} (G D U : Claim W)
    (hb : Bridge G D U) (w : W) (hg : G w) (hu : ¬ U w) : ¬ D w :=
  fun hd => hu (hb w ⟨hg, hd⟩)

theorem new_commitment_required {W : Type} (G D U : Claim W)
    (hn : ¬ Entails G U) (hb : Bridge G D U) : NewCommitment G D :=
  fun hd => hn (bridge_composition G D U hd hb)

theorem indeterminate_requires_new {W : Type} (G D U : Claim W)
    (hi : Indeterminate G U) (hb : Bridge G D U) : NewCommitment G D := by
  obtain ⟨w, hw, hn⟩ := hi.2
  exact new_commitment_required G D U (fun h => hn (h w hw)) hb

-- Distinguish inconsistency from a successful nonvacuous explanation.
def LiveBridge {W : Type} (G D U : Claim W) : Prop :=
  Bridge G D U ∧ Satisfiable (Refine G D)

theorem target_live_bridge {W : Type} (G U : Claim W)
    (hi : Indeterminate G U) : LiveBridge G U U :=
  ⟨fun _ h => h.2, hi.1⟩

theorem live_bridge_not_base_impossible {W : Type} (G D U : Claim W)
    (h : LiveBridge G D U) : ¬ Entails G (fun w => ¬ D w) := by
  obtain ⟨w, hg, hd⟩ := h.2
  exact fun hn => hn w hg hd

-- Independent evidential support is a separate input; these statements
-- do not identify entailment with philosophical justification.
def EvidenceAdmissible {W : Type} (G E : Claim W) : Prop :=
  Satisfiable E ∧ Entails E G

def EvidenceSupports {W : Type} (E D : Claim W) : Prop :=
  Entails E D

theorem supported_bridge_yields_target {W : Type} (G E D U : Claim W)
    (he : EvidenceAdmissible G E) (hs : EvidenceSupports E D)
    (hb : Bridge G D U) : Entails E U :=
  fun w hw => hb w ⟨he.2 w hw, hs w hw⟩

theorem supporting_evidence_excludes_countermodel {W : Type}
    (G E D U : Claim W) (he : EvidenceAdmissible G E)
    (hs : EvidenceSupports E D) (hb : Bridge G D U)
    (w : W) (hu : ¬ U w) : ¬ E w :=
  fun hw => hu (supported_bridge_yields_target G E D U he hs hb w hw)

-- A first-order example: one root always exists; a second may exist.
def First (w x : Bool) : Prop :=
  x = false ∨ (w = false ∧ x = true)

def ExactlyOne {A : Type} (P : A → Prop) : Prop :=
  ∃ x, P x ∧ ∀ y, P y → y = x

def U (w : Bool) : Prop := ExactlyOne (First w)
def G (_ : Bool) : Prop := True
def D (w : Bool) : Prop := w = true

theorem first_exists (w : Bool) : ∃ x, First w x :=
  ⟨false, Or.inl rfl⟩

theorem unique_true : U true := by
  refine ⟨false, Or.inl rfl, ?_⟩
  intro y hy
  simpa [First] using hy

theorem plural_false : ¬ U false := by
  intro h
  obtain ⟨x, _, hx⟩ := h
  have h0 : false = x := hx false (Or.inl rfl)
  have h1 : true = x := hx true (Or.inr ⟨rfl, rfl⟩)
  have hbad : false = true := h0.trans h1.symm
  cases hbad

theorem concrete_indeterminate : Indeterminate G U :=
  ⟨⟨true, True.intro, unique_true⟩, ⟨false, True.intro, plural_false⟩⟩

theorem concrete_bridge : Bridge G D U := by
  intro w hw
  have h : w = true := hw.2
  subst w
  exact unique_true

theorem concrete_live_bridge : LiveBridge G D U :=
  ⟨concrete_bridge, ⟨true, True.intro, rfl⟩⟩

theorem concrete_new : NewCommitment G D :=
  indeterminate_requires_new G D U concrete_indeterminate concrete_bridge

-- One and the same new bridge can have a supporting evidence class
-- or lack support from the original class. Neither choice by itself
-- establishes the philosophical independence or legitimacy of evidence.
theorem concrete_supported :
    ∃ E : Claim Bool, EvidenceAdmissible G E ∧ EvidenceSupports E D :=
  ⟨D, ⟨⟨true, rfl⟩, fun _ _ => True.intro⟩, fun _ h => h⟩

theorem concrete_unsupported :
    ∃ E : Claim Bool, EvidenceAdmissible G E ∧ ¬ EvidenceSupports E D :=
  ⟨G, ⟨⟨true, True.intro⟩, fun _ h => h⟩, concrete_new⟩

-- Local deductive gain: the refined theory settles U while the base
-- leaves both options open. This does not score the rival worldviews.
def LocalGain {W : Type} (G T U : Claim W) : Prop :=
  Satisfiable T ∧ Entails T U ∧ Indeterminate G U

theorem concrete_local_gain : LocalGain G (Refine G D) U :=
  ⟨concrete_live_bridge.2, concrete_bridge, concrete_indeterminate⟩

-- Explicit toy bookkeeping: one unresolved number-question is saved.
-- Any additional burdens are parameters, not inferred from entailment.
def Score (extra unresolvedNumber : Nat) : Nat := extra + unresolvedNumber

def Advantage (tExtra nExtra : Nat) : Prop :=
  Score tExtra 0 < Score nExtra 1

theorem exact_conditional_advantage (tExtra nExtra : Nat) :
    Advantage tExtra nExtra ↔ tExtra ≤ nExtra := by
  unfold Advantage Score
  omega

theorem parity_if_one_extra (nExtra : Nat) :
    Score (nExtra + 1) 0 = Score nExtra 1 := by
  simp [Score]

theorem reversal_if_two_extra (nExtra : Nat) :
    Score nExtra 1 < Score (nExtra + 2) 0 := by
  unfold Score
  omega

-- Fixed deductive data are compatible with all three outcomes under
-- different assignments of extra burdens in the explicitly chosen metric.
theorem same_local_gain_advantage :
    LocalGain G (Refine G D) U ∧ Advantage 0 0 :=
  ⟨concrete_local_gain, (exact_conditional_advantage 0 0).mpr (by decide)⟩

theorem same_local_gain_parity :
    LocalGain G (Refine G D) U ∧ Score 1 0 = Score 0 1 :=
  ⟨concrete_local_gain, parity_if_one_extra 0⟩

theorem same_local_gain_reversal :
    LocalGain G (Refine G D) U ∧ Score 0 1 < Score 2 0 :=
  ⟨concrete_local_gain, reversal_if_two_extra 0⟩

theorem no_unconditional_advantage_from_local_gain :
    ¬ (∀ t n : Nat, LocalGain G (Refine G D) U → Advantage t n) := by
  intro h
  have hbad := (exact_conditional_advantage 1 0).mp (h 1 0 concrete_local_gain)
  exact (by decide : ¬ (1 : Nat) ≤ 0) hbad

end OIT.GelExplanatoryAdvantageAudit

#print axioms OIT.GelExplanatoryAdvantageAudit.bridge_composition
#print axioms OIT.GelExplanatoryAdvantageAudit.countermodel_excludes_bridge
#print axioms OIT.GelExplanatoryAdvantageAudit.new_commitment_required
#print axioms OIT.GelExplanatoryAdvantageAudit.indeterminate_requires_new
#print axioms OIT.GelExplanatoryAdvantageAudit.target_live_bridge
#print axioms OIT.GelExplanatoryAdvantageAudit.live_bridge_not_base_impossible
#print axioms OIT.GelExplanatoryAdvantageAudit.supported_bridge_yields_target
#print axioms OIT.GelExplanatoryAdvantageAudit.supporting_evidence_excludes_countermodel
#print axioms OIT.GelExplanatoryAdvantageAudit.first_exists
#print axioms OIT.GelExplanatoryAdvantageAudit.unique_true
#print axioms OIT.GelExplanatoryAdvantageAudit.plural_false
#print axioms OIT.GelExplanatoryAdvantageAudit.concrete_indeterminate
#print axioms OIT.GelExplanatoryAdvantageAudit.concrete_bridge
#print axioms OIT.GelExplanatoryAdvantageAudit.concrete_live_bridge
#print axioms OIT.GelExplanatoryAdvantageAudit.concrete_new
#print axioms OIT.GelExplanatoryAdvantageAudit.concrete_supported
#print axioms OIT.GelExplanatoryAdvantageAudit.concrete_unsupported
#print axioms OIT.GelExplanatoryAdvantageAudit.concrete_local_gain
#print axioms OIT.GelExplanatoryAdvantageAudit.exact_conditional_advantage
#print axioms OIT.GelExplanatoryAdvantageAudit.parity_if_one_extra
#print axioms OIT.GelExplanatoryAdvantageAudit.reversal_if_two_extra
#print axioms OIT.GelExplanatoryAdvantageAudit.same_local_gain_advantage
#print axioms OIT.GelExplanatoryAdvantageAudit.same_local_gain_parity
#print axioms OIT.GelExplanatoryAdvantageAudit.same_local_gain_reversal
#print axioms OIT.GelExplanatoryAdvantageAudit.no_unconditional_advantage_from_local_gain
#eval Lean.versionString
