import Mathlib

/-!
OIT — Reconstruction Fidelity and Warrant Audit.

Response to the reconstruction objection. Distinguish (1) the author's
asserted premises, (2) the subset admitted by an explicitly fixed warrant
rule, (3) semantic accuracy relative to externally supplied reference
interpretations, and (4) consequence. A reference interpretation is an
input, not a theorem about the intended meaning of a natural-language
text. No universal criterion of independent warrant or fidelity is proved.

The optional deductive warrant condition below is deliberately stronger
than merely recording a warrant judgment. It is not a model of every
kind of evidence. Quantification over predicates is semantic metatheory.
-/
namespace OIT.ReconstructionFidelity

abbrev Claim (W : Type) := W → Prop
abbrev Premises (I W : Type) := I → W → Prop

def Entails {W : Type} (g q : Claim W) : Prop := ∀ w, g w → q w
def Sat {W : Type} (g : Claim W) : Prop := ∃ w, g w
def Open {W : Type} (g q : Claim W) : Prop :=
  (∃ w, g w ∧ q w) ∧ (∃ w, g w ∧ ¬ q w)
def Basis {I W : Type} (p : Premises I W) (s : I → Prop) : Claim W :=
  fun w => ∀ i, s i → p i w
def Accepted {I : Type} (s k : I → Prop) : I → Prop :=
  fun i => s i ∧ k i
def Residual {I : Type} (s k : I → Prop) : I → Prop :=
  fun i => s i ∧ ¬ k i
def Coverage {I : Type} (s t : I → Prop) : Prop := ∀ i, s i → t i
def NoInvention {I : Type} (s t : I → Prop) : Prop := ∀ i, t i → s i
def ExactRecord {I : Type} (s t : I → Prop) : Prop := ∀ i, s i ↔ t i

theorem record_exact {I : Type} (s t : I → Prop) :
    ExactRecord s t ↔ Coverage s t ∧ NoInvention s t := by
  constructor
  · intro h
    exact ⟨fun i => (h i).mp, fun i => (h i).mpr⟩
  · intro h i
    exact ⟨h.1 i, h.2 i⟩

theorem coverage_reverses_models {I W : Type} (p : Premises I W)
    (s t : I → Prop) (h : Coverage s t) :
    Entails (Basis p t) (Basis p s) :=
  fun _ hw i hi => hw i (h i hi)

theorem exact_record_models {I W : Type} (p : Premises I W)
    (s t : I → Prop) (h : ExactRecord s t) :
    ∀ w, Basis p s w ↔ Basis p t w := by
  intro w
  exact ⟨fun hw i hi => hw i ((h i).mpr hi),
    fun hw i hi => hw i ((h i).mp hi)⟩

theorem exact_record_verdict {I W : Type} (p : Premises I W)
    (s t : I → Prop) (q : Claim W) (h : ExactRecord s t) :
    Entails (Basis p s) q ↔ Entails (Basis p t) q :=
  ⟨fun hq w hw => hq w ((exact_record_models p s t h w).mpr hw),
    fun hq w hw => hq w ((exact_record_models p s t h w).mp hw)⟩

-- Record exactness concerns indexed premises, not their interpretation.
-- The next condition compares supplied semantics, including the target.
def SemanticFidelity {I W : Type} (ref p : Premises I W)
    (s : I → Prop) (target q : Claim W) : Prop :=
  (∀ i, s i → ∀ w, ref i w ↔ p i w) ∧ (∀ w, target w ↔ q w)

theorem faithful_models {I W : Type} (ref p : Premises I W)
    (s t : I → Prop) (target q : Claim W)
    (hr : ExactRecord s t) (hf : SemanticFidelity ref p s target q) :
    ∀ w, Basis ref s w ↔ Basis p t w := by
  intro w
  constructor
  · intro hw i hi
    have hs := (hr i).mpr hi
    exact (hf.1 i hs w).mp (hw i hs)
  · intro hw i hi
    exact (hf.1 i hi w).mpr (hw i ((hr i).mp hi))

theorem faithful_verdict {I W : Type} (ref p : Premises I W)
    (s t : I → Prop) (target q : Claim W)
    (hr : ExactRecord s t) (hf : SemanticFidelity ref p s target q) :
    Entails (Basis ref s) target ↔ Entails (Basis p t) q := by
  constructor
  · intro h w hw
    exact (hf.2 w).mp (h w ((faithful_models ref p s t target q hr hf w).mpr hw))
  · intro h w hw
    exact (hf.2 w).mpr (h w ((faithful_models ref p s t target q hr hf w).mp hw))

theorem faithful_open {I W : Type} (ref p : Premises I W)
    (s t : I → Prop) (target q : Claim W)
    (hr : ExactRecord s t) (hf : SemanticFidelity ref p s target q) :
    Open (Basis ref s) target ↔ Open (Basis p t) q := by
  constructor
  · rintro ⟨⟨x, hx, hp⟩, ⟨y, hy, hn⟩⟩
    exact ⟨⟨x, (faithful_models ref p s t target q hr hf x).mp hx,
      (hf.2 x).mp hp⟩,
      ⟨y, (faithful_models ref p s t target q hr hf y).mp hy,
      fun h => hn ((hf.2 y).mpr h)⟩⟩
  · rintro ⟨⟨x, hx, hp⟩, ⟨y, hy, hn⟩⟩
    exact ⟨⟨x, (faithful_models ref p s t target q hr hf x).mpr hx,
      (hf.2 x).mpr hp⟩,
      ⟨y, (faithful_models ref p s t target q hr hf y).mpr hy,
      fun h => hn ((hf.2 y).mp h)⟩⟩

theorem full_implies_accepted {I W : Type} (p : Premises I W)
    (s k : I → Prop) :
    Entails (Basis p s) (Basis p (Accepted s k)) :=
  fun _ hw i hi => hw i hi.1

theorem accepted_entailment_implies_full {I W : Type} (p : Premises I W)
    (s k : I → Prop) (q : Claim W)
    (h : Entails (Basis p (Accepted s k)) q) :
    Entails (Basis p s) q :=
  fun w hw => h w (full_implies_accepted p s k w hw)

theorem full_countermodel_transfers {I W : Type} (p : Premises I W)
    (s k : I → Prop) (q : Claim W)
    (h : ∃ w, Basis p s w ∧ ¬ q w) :
    ∃ w, Basis p (Accepted s k) w ∧ ¬ q w := by
  obtain ⟨w, hw, hn⟩ := h
  exact ⟨w, full_implies_accepted p s k w hw, hn⟩

theorem residual_exact {I W : Type} (p : Premises I W)
    (s k : I → Prop) (w : W) :
    Basis p s w ↔ Basis p (Accepted s k) w ∧ Basis p (Residual s k) w := by
  classical
  constructor
  · intro h
    exact ⟨fun i hi => h i hi.1, fun i hi => h i hi.1⟩
  · intro h i hi
    by_cases hk : k i
    · exact h.1 i ⟨hi, hk⟩
    · exact h.2 i ⟨hi, hk⟩

-- If the full argument is valid, a countermodel of the accepted subset
-- must falsify some asserted but nonaccepted premise.
theorem valid_full_countermodel_locates_gap {I W : Type}
    (p : Premises I W) (s k : I → Prop) (q : Claim W)
    (hv : Entails (Basis p s) q) (w : W)
    (ha : Basis p (Accepted s k) w) (hn : ¬ q w) :
    ∃ i, s i ∧ ¬ k i ∧ ¬ p i w := by
  classical
  by_contra h
  apply hn
  apply hv w
  intro i hi
  by_cases hk : k i
  · exact ha i ⟨hi, hk⟩
  · by_contra hp
    exact h ⟨i, hi, hk, hp⟩

-- If an omitted premise is already entailed by the accepted subset,
-- its omission cannot create a new semantic countermodel.
theorem redundant_residual_preserves_models {I W : Type}
    (p : Premises I W) (s k : I → Prop)
    (h : ∀ i, Residual s k i → Entails (Basis p (Accepted s k)) (p i)) :
    ∀ w, Basis p s w ↔ Basis p (Accepted s k) w := by
  intro w
  constructor
  · exact full_implies_accepted p s k w
  · intro hw
    exact (residual_exact p s k w).mpr ⟨hw, fun i hi => h i hi w hw⟩

def Sufficient {W : Type} (g b q : Claim W) : Prop :=
  ∀ w, g w → b w → q w

theorem residual_sufficient_exact {I W : Type} (p : Premises I W)
    (s k : I → Prop) (q : Claim W) :
    Entails (Basis p s) q ↔
      Sufficient (Basis p (Accepted s k)) (Basis p (Residual s k)) q := by
  constructor
  · intro h w ha hr
    exact h w ((residual_exact p s k w).mpr ⟨ha, hr⟩)
  · intro h w hw
    have hh := (residual_exact p s k w).mp hw
    exact h w hh.1 hh.2

-- Semantic weakness relative to the accepted base, not an independently
-- warranted or uniquely syntactic additional premise.
theorem target_is_weakest {W : Type} (g q : Claim W) :
    Sufficient g q q ∧ ∀ b, Sufficient g b q → ∀ w, g w → b w → q w :=
  ⟨fun _ _ h => h, fun _ h => h⟩

-- A substantive additional deductive evidence condition. The choice
-- of e and whether it is independent of the target remain external.
def EvidenceWarrants {I W : Type} (e : Claim W) (p : Premises I W)
    (s k : I → Prop) : Prop :=
  ∀ i, Accepted s k i → Entails e (p i)

theorem evidence_entails_accepted {I W : Type} (e : Claim W)
    (p : Premises I W) (s k : I → Prop)
    (h : EvidenceWarrants e p s k) :
    Entails e (Basis p (Accepted s k)) :=
  fun w hw i hi => h i hi w hw

theorem evidence_entails_conclusion {I W : Type} (e : Claim W)
    (p : Premises I W) (s k : I → Prop) (q : Claim W)
    (hw : EvidenceWarrants e p s k)
    (hv : Entails (Basis p (Accepted s k)) q) : Entails e q :=
  fun w he => hv w (evidence_entails_accepted e p s k hw w he)

theorem evidence_countermodel_blocks {I W : Type} (e : Claim W)
    (p : Premises I W) (s k : I → Prop) (q : Claim W)
    (hc : ∃ w, e w ∧ ¬ q w) :
    ¬ (EvidenceWarrants e p s k ∧ Entails (Basis p (Accepted s k)) q) := by
  rintro ⟨hw, hv⟩
  obtain ⟨w, he, hn⟩ := hc
  exact hn (evidence_entails_conclusion e p s k q hw hv w he)

-- A faithful record can still support different verdicts under different
-- semantic assignments. The index labels alone cannot check meaning.
def All (_ : Unit) : Prop := True
def NoneK (_ : Unit) : Prop := False
def PTrue (_ : Unit) (_ : Bool) : Prop := True
def PTarget (_ : Unit) (w : Bool) : Prop := w = true
def Target (w : Bool) : Prop := w = true

theorem same_record : ExactRecord All All := fun _ => Iff.rfl

theorem full_valid : Entails (Basis PTarget All) Target :=
  fun _ hw => hw () True.intro

theorem full_live : Sat (Basis PTarget All) :=
  ⟨true, fun _ _ => rfl⟩

theorem omitted_open : Open (Basis PTarget (Accepted All NoneK)) Target := by
  refine ⟨⟨true, ?_, rfl⟩, ⟨false, ?_, ?_⟩⟩
  · intro _ h
    exact False.elim h.2
  · intro _ h
    exact False.elim h.2
  · change (false : Bool) ≠ true
    decide

theorem omission_is_not_invalidity :
    Sat (Basis PTarget All) ∧ Entails (Basis PTarget All) Target ∧
      Open (Basis PTarget (Accepted All NoneK)) Target :=
  ⟨full_live, full_valid, omitted_open⟩

theorem alternative_invalid : ¬ Entails (Basis PTrue All) Target := by
  intro h
  have hh := h false (fun _ _ => True.intro)
  change (false : Bool) = true at hh
  exact (by decide : (false : Bool) ≠ true) hh

theorem record_not_enough :
    ExactRecord All All ∧ Entails (Basis PTarget All) Target ∧
      ¬ Entails (Basis PTrue All) Target :=
  ⟨same_record, full_valid, alternative_invalid⟩

theorem alternative_not_faithful :
    ¬ SemanticFidelity PTarget PTrue All Target Target := by
  intro h
  have hf := (h.1 () True.intro false).mpr True.intro
  change (false : Bool) = true at hf
  exact (by decide : (false : Bool) ≠ true) hf

-- Any binary report based on the same record alone cannot distinguish
-- these two interpretations. This is not an impossibility result for
-- procedures that receive additional semantic or textual information.
theorem record_only_classifier_impossible :
    ¬ ∃ verdict : Prop,
      (verdict ↔ Entails (Basis PTarget All) Target) ∧
      (verdict ↔ Entails (Basis PTrue All) Target) := by
  rintro ⟨v, hp, hn⟩
  exact alternative_invalid (hn.mp (hp.mpr full_valid))

-- Claude's modus-ponens objection: relative equivalence of bridge and
-- conclusion does not require their global equivalence.
abbrev World := Bool × Bool
def Man (w : World) : Prop := w.1 = true
def Mortal (w : World) : Prop := w.2 = true
def Bridge (w : World) : Prop := Man w → Mortal w

theorem bridge_relative_equivalence :
    ∀ w, Man w → (Bridge w ↔ Mortal w) :=
  fun _ hm => ⟨fun h => h hm, fun h _ => h⟩

theorem bridge_global_nonequivalence :
    ¬ (∀ w, Bridge w ↔ Mortal w) := by
  intro h
  have hb : Bridge (false, false) := by
    intro hm
    change (false : Bool) = true at hm
    exact False.elim ((by decide : (false : Bool) ≠ true) hm)
  have ht := (h (false, false)).mp hb
  change (false : Bool) = true at ht
  exact (by decide : (false : Bool) ≠ true) ht

theorem modus_ponens_bridge : Sufficient Man Bridge Mortal :=
  fun _ hm hb => hb hm

-- A merely fixed rule can admit a target-encoding premise. Deductive
-- warrant would need separately specified evidence that entails it.
theorem fixed_warrant_not_evidence :
    Entails (Basis PTarget (Accepted All All)) Target ∧
      ¬ EvidenceWarrants (fun _ => True) PTarget All All := by
  constructor
  · intro w hw
    exact hw () ⟨True.intro, True.intro⟩
  · intro h
    have ht := h () ⟨True.intro, True.intro⟩ false True.intro
    change (false : Bool) = true at ht
    exact (by decide : (false : Bool) ≠ true) ht

end OIT.ReconstructionFidelity

#print axioms OIT.ReconstructionFidelity.record_exact
#print axioms OIT.ReconstructionFidelity.coverage_reverses_models
#print axioms OIT.ReconstructionFidelity.exact_record_models
#print axioms OIT.ReconstructionFidelity.exact_record_verdict
#print axioms OIT.ReconstructionFidelity.faithful_models
#print axioms OIT.ReconstructionFidelity.faithful_verdict
#print axioms OIT.ReconstructionFidelity.faithful_open
#print axioms OIT.ReconstructionFidelity.full_implies_accepted
#print axioms OIT.ReconstructionFidelity.accepted_entailment_implies_full
#print axioms OIT.ReconstructionFidelity.full_countermodel_transfers
#print axioms OIT.ReconstructionFidelity.residual_exact
#print axioms OIT.ReconstructionFidelity.valid_full_countermodel_locates_gap
#print axioms OIT.ReconstructionFidelity.redundant_residual_preserves_models
#print axioms OIT.ReconstructionFidelity.residual_sufficient_exact
#print axioms OIT.ReconstructionFidelity.target_is_weakest
#print axioms OIT.ReconstructionFidelity.evidence_entails_accepted
#print axioms OIT.ReconstructionFidelity.evidence_entails_conclusion
#print axioms OIT.ReconstructionFidelity.evidence_countermodel_blocks
#print axioms OIT.ReconstructionFidelity.same_record
#print axioms OIT.ReconstructionFidelity.full_valid
#print axioms OIT.ReconstructionFidelity.full_live
#print axioms OIT.ReconstructionFidelity.omitted_open
#print axioms OIT.ReconstructionFidelity.omission_is_not_invalidity
#print axioms OIT.ReconstructionFidelity.alternative_invalid
#print axioms OIT.ReconstructionFidelity.record_not_enough
#print axioms OIT.ReconstructionFidelity.alternative_not_faithful
#print axioms OIT.ReconstructionFidelity.record_only_classifier_impossible
#print axioms OIT.ReconstructionFidelity.bridge_relative_equivalence
#print axioms OIT.ReconstructionFidelity.bridge_global_nonequivalence
#print axioms OIT.ReconstructionFidelity.modus_ponens_bridge
#print axioms OIT.ReconstructionFidelity.fixed_warrant_not_evidence
#eval Lean.versionString


/-!
Review revision IV: cross-space reconstruction fidelity.
Reference and candidate models need not have the same carrier. Relational
correspondence must preserve the target on related admissible models.
Directional coverage transfers validity and countermodels in opposite
directions. These are conditional semantic certificates, not an automatic
method of establishing fidelity to natural-language texts.
-/
namespace OIT.CrossSpaceFidelity

open OIT.ReconstructionFidelity (Entails Sat Open)

variable {A B : Type}

def ForwardCover (g : A → Prop) (h : B → Prop) (R : A → B → Prop) : Prop :=
  ∀ a, g a → ∃ b, h b ∧ R a b

def BackwardCover (g : A → Prop) (h : B → Prop) (R : A → B → Prop) : Prop :=
  ∀ b, h b → ∃ a, g a ∧ R a b

def TargetAgreement (g : A → Prop) (h : B → Prop) (R : A → B → Prop)
    (p : A → Prop) (q : B → Prop) : Prop :=
  ∀ a b, g a → h b → R a b → (p a ↔ q b)

def Faithful (g : A → Prop) (h : B → Prop) (R : A → B → Prop)
    (p : A → Prop) (q : B → Prop) : Prop :=
  ForwardCover g h R ∧ BackwardCover g h R ∧ TargetAgreement g h R p q

def Has (g : A → Prop) (p : A → Prop) : Prop := ∃ a, g a ∧ p a

theorem forward_witness (g : A → Prop) (h : B → Prop) (R : A → B → Prop)
    (p : A → Prop) (q : B → Prop)
    (hf : ForwardCover g h R) (ht : TargetAgreement g h R p q) :
    Has g p → Has h q := by
  rintro ⟨a, ha, hp⟩
  obtain ⟨b, hb, hr⟩ := hf a ha
  exact ⟨b, hb, (ht a b ha hb hr).mp hp⟩

theorem backward_witness (g : A → Prop) (h : B → Prop) (R : A → B → Prop)
    (p : A → Prop) (q : B → Prop)
    (hf : BackwardCover g h R) (ht : TargetAgreement g h R p q) :
    Has h q → Has g p := by
  rintro ⟨b, hb, hq⟩
  obtain ⟨a, ha, hr⟩ := hf b hb
  exact ⟨a, ha, (ht a b ha hb hr).mpr hq⟩

theorem neg_agreement (g : A → Prop) (h : B → Prop) (R : A → B → Prop)
    (p : A → Prop) (q : B → Prop) (ht : TargetAgreement g h R p q) :
    TargetAgreement g h R (fun a => ¬ p a) (fun b => ¬ q b) := by
  intro a b ha hb hr
  have e := ht a b ha hb hr
  exact ⟨fun hn hq => hn (e.mpr hq), fun hn hp => hn (e.mp hp)⟩

theorem forward_validity_back (g : A → Prop) (h : B → Prop) (R : A → B → Prop)
    (p : A → Prop) (q : B → Prop)
    (hf : ForwardCover g h R) (ht : TargetAgreement g h R p q) :
    Entails h q → Entails g p := by
  intro hv a ha
  obtain ⟨b, hb, hr⟩ := hf a ha
  exact (ht a b ha hb hr).mpr (hv b hb)

theorem backward_validity_forward (g : A → Prop) (h : B → Prop) (R : A → B → Prop)
    (p : A → Prop) (q : B → Prop)
    (hf : BackwardCover g h R) (ht : TargetAgreement g h R p q) :
    Entails g p → Entails h q := by
  intro hv b hb
  obtain ⟨a, ha, hr⟩ := hf b hb
  exact (ht a b ha hb hr).mp (hv a ha)

theorem faithful_validity (g : A → Prop) (h : B → Prop) (R : A → B → Prop)
    (p : A → Prop) (q : B → Prop) (hf : Faithful g h R p q) :
    Entails g p ↔ Entails h q :=
  ⟨backward_validity_forward g h R p q hf.2.1 hf.2.2,
    forward_validity_back g h R p q hf.1 hf.2.2⟩

theorem faithful_sat (g : A → Prop) (h : B → Prop) (R : A → B → Prop)
    (p : A → Prop) (q : B → Prop) (hf : Faithful g h R p q) :
    Sat g ↔ Sat h := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨b, hb, _⟩ := hf.1 a ha
    exact ⟨b, hb⟩
  · rintro ⟨b, hb⟩
    obtain ⟨a, ha, _⟩ := hf.2.1 b hb
    exact ⟨a, ha⟩

theorem faithful_polarities (g : A → Prop) (h : B → Prop) (R : A → B → Prop)
    (p : A → Prop) (q : B → Prop) (hf : Faithful g h R p q) :
    (Has g p ↔ Has h q) ∧
    (Has g (fun a => ¬ p a) ↔ Has h (fun b => ¬ q b)) := by
  have hn := neg_agreement g h R p q hf.2.2
  exact ⟨⟨forward_witness g h R p q hf.1 hf.2.2,
    backward_witness g h R p q hf.2.1 hf.2.2⟩,
    ⟨forward_witness g h R _ _ hf.1 hn,
    backward_witness g h R _ _ hf.2.1 hn⟩⟩

theorem faithful_open (g : A → Prop) (h : B → Prop) (R : A → B → Prop)
    (p : A → Prop) (q : B → Prop) (hf : Faithful g h R p q) :
    Open g p ↔ Open h q := by
  have hh := faithful_polarities g h R p q hf
  exact ⟨fun ho => ⟨hh.1.mp ho.1, hh.2.mp ho.2⟩,
    fun ho => ⟨hh.1.mpr ho.1, hh.2.mpr ho.2⟩⟩

-- For this one target, matching witness polarities is exactly equivalent
-- to existence of a two-way covering, target-preserving relation.
-- This weaker target-relative criterion does not preserve other formulas.
theorem polarity_relation_exact (g : A → Prop) (h : B → Prop)
    (p : A → Prop) (q : B → Prop) :
    (∃ R : A → B → Prop, Faithful g h R p q) ↔
      ((Has g p ↔ Has h q) ∧
       (Has g (fun a => ¬ p a) ↔ Has h (fun b => ¬ q b))) := by
  classical
  constructor
  · rintro ⟨R, hr⟩
    exact faithful_polarities g h R p q hr
  · intro hh
    refine ⟨fun a b => p a ↔ q b, ?_, ?_, ?_⟩
    · intro a ha
      by_cases hp : p a
      · obtain ⟨b, hb, hq⟩ := hh.1.mp ⟨a, ha, hp⟩
        exact ⟨b, hb, ⟨fun _ => hq, fun _ => hp⟩⟩
      · obtain ⟨b, hb, hq⟩ := hh.2.mp ⟨a, ha, hp⟩
        exact ⟨b, hb, ⟨fun hpa => False.elim (hp hpa),
          fun hqb => False.elim (hq hqb)⟩⟩
    · intro b hb
      by_cases hq : q b
      · obtain ⟨a, ha, hp⟩ := hh.1.mpr ⟨b, hb, hq⟩
        exact ⟨a, ha, ⟨fun _ => hq, fun _ => hp⟩⟩
      · obtain ⟨a, ha, hp⟩ := hh.2.mpr ⟨b, hb, hq⟩
        exact ⟨a, ha, ⟨fun hpa => False.elim (hp hpa),
          fun hqb => False.elim (hq hqb)⟩⟩
    · intro a b ha hb hr
      exact hr

-- Cross-space example: a single candidate model represents only the
-- positive reference model. Backward coverage is true; forward fails.
namespace Example

def g (_ : Bool) : Prop := True
def h (_ : Unit) : Prop := True
def p (a : Bool) : Prop := a = true
def q (_ : Unit) : Prop := True
def rel (a : Bool) (_ : Unit) : Prop := a = true

theorem one_way_not_faithful :
    BackwardCover g h rel ∧ TargetAgreement g h rel p q ∧
      ¬ ForwardCover g h rel ∧ Entails h q ∧ ¬ Entails g p := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    exact ⟨true, True.intro, rfl⟩
  · intro a b ha hb hr
    exact ⟨fun _ => True.intro, fun _ => hr⟩
  · intro hf
    obtain ⟨b, hb, hr⟩ := hf false True.intro
    exact (by decide : (false : Bool) ≠ true) hr
  · intro b hb
    exact True.intro
  · intro hv
    exact (by decide : (false : Bool) ≠ true) (hv false True.intro)

end Example
end OIT.CrossSpaceFidelity

#print axioms OIT.CrossSpaceFidelity.forward_witness
#print axioms OIT.CrossSpaceFidelity.backward_witness
#print axioms OIT.CrossSpaceFidelity.neg_agreement
#print axioms OIT.CrossSpaceFidelity.forward_validity_back
#print axioms OIT.CrossSpaceFidelity.backward_validity_forward
#print axioms OIT.CrossSpaceFidelity.faithful_validity
#print axioms OIT.CrossSpaceFidelity.faithful_sat
#print axioms OIT.CrossSpaceFidelity.faithful_polarities
#print axioms OIT.CrossSpaceFidelity.faithful_open
#print axioms OIT.CrossSpaceFidelity.polarity_relation_exact
#print axioms OIT.CrossSpaceFidelity.Example.one_way_not_faithful
