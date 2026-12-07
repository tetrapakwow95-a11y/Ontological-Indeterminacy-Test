import Mathlib

/-!
OIT — Independent Evidence and Target-Deletion Audit.
"Independent" here refers to an explicitly specified evidence base
with the target assumption deleted, not to psychological, historical,
statistical or causal independence. Semantic sufficiency is not by
itself a proof of circularity. Joint evidence may settle a target
even when each contribution is individually independent of it.
All quantification over claims is metatheoretic.
-/
namespace OIT.IndependentEvidenceAudit

abbrev Claim (W : Type) := W → Prop

def Entails {W : Type} (g q : Claim W) : Prop :=
  ∀ w, g w → q w

def Joint {W : Type} (g e : Claim W) : Claim W :=
  fun w => g w ∧ e w

def Neg {W : Type} (q : Claim W) : Claim W := fun w => ¬ q w

def Live {W : Type} (g : Claim W) : Prop := ∃ w, g w

def Counter {W : Type} (g q : Claim W) : Prop :=
  ∃ w, g w ∧ ¬ q w

def OpenTarget {W : Type} (g q : Claim W) : Prop :=
  Live (Joint g q) ∧ Counter g q

def Sufficient {W : Type} (g b q : Claim W) : Prop :=
  Entails (Joint g b) q

def Supported {W : Type} (g e b : Claim W) : Prop :=
  Entails (Joint g e) b

def TargetDeleted {W : Type} (g e q b : Claim W) : Prop :=
  Entails (Joint g e) b

def TargetAssisted {W : Type} (g e q b : Claim W) : Prop :=
  Entails (Joint (Joint g e) q) b

def FourCells {W : Type} (g e q : Claim W) : Prop :=
  Live (Joint (Joint g e) q) ∧
  Live (Joint (Joint g e) (Neg q)) ∧
  Live (Joint (Joint g (Neg e)) q) ∧
  Live (Joint (Joint g (Neg e)) (Neg q))

theorem evidence_transport {W : Type} (g e b q : Claim W)
    (hb : Sufficient g b q) (he : Supported g e b) :
    Entails (Joint g e) q :=
  fun w hw => hb w ⟨hw.1, he w hw⟩

theorem evidence_counter_blocks_bridge {W : Type} (g e b q : Claim W)
    (hb : Sufficient g b q) (hm : Counter (Joint g e) q) :
    ¬ Supported g e b := by
  intro he
  obtain ⟨w, hw, hn⟩ := hm
  exact hn (evidence_transport g e b q hb he w hw)

theorem evidence_counter_is_bridge_counter {W : Type}
    (g e b q : Claim W) (hb : Sufficient g b q)
    (hm : Counter (Joint g e) q) : Counter (Joint g e) b := by
  obtain ⟨w, hw, hn⟩ := hm
  exact ⟨w, hw, fun h => hn (hb w ⟨hw.1, h⟩)⟩

theorem deleted_implies_assisted {W : Type} (g e q b : Claim W)
    (hd : TargetDeleted g e q b) : TargetAssisted g e q b :=
  fun w hw => hd w hw.1

theorem assisted_plus_negative_slice {W : Type} (g e q b : Claim W)
    (hp : TargetAssisted g e q b)
    (hn : Entails (Joint (Joint g e) (Neg q)) b) :
    TargetDeleted g e q b := by
  classical
  intro w hw
  by_cases h : q w
  · exact hp w ⟨hw, h⟩
  · exact hn w ⟨hw, h⟩

theorem exact_deletion_test {W : Type} (g e q b : Claim W) :
    TargetDeleted g e q b ↔
      TargetAssisted g e q b ∧
      Entails (Joint (Joint g e) (Neg q)) b := by
  constructor
  · intro h
    exact ⟨deleted_implies_assisted g e q b h, fun w hw => h w hw.1⟩
  · rintro ⟨hp, hn⟩
    exact assisted_plus_negative_slice g e q b hp hn

theorem sufficient_assisted_iff_agreement {W : Type} (g e q b : Claim W)
    (hs : Sufficient g b q) :
    TargetAssisted g e q b ↔
      ∀ w, Joint g e w → (q w ↔ b w) := by
  constructor
  · intro ha w hw
    exact ⟨fun hq => ha w ⟨hw, hq⟩, fun hb => hs w ⟨hw.1, hb⟩⟩
  · intro ha w hw
    exact (ha w hw.1).mp hw.2

theorem assisted_not_deleted_under_counter {W : Type}
    (g e q b : Claim W) (hs : Sufficient g b q)
    (ha : TargetAssisted g e q b) (hm : Counter (Joint g e) q) :
    TargetAssisted g e q b ∧ ¬ TargetDeleted g e q b :=
  ⟨ha, evidence_counter_blocks_bridge g e b q hs hm⟩

theorem negative_slice_forbids_bridge {W : Type}
    (g e q b : Claim W) (hs : Sufficient g b q) :
    Entails (Joint (Joint g e) (Neg q)) (Neg b) :=
  fun w hw hb => hw.2 (hs w ⟨hw.1.1, hb⟩)

theorem exact_supported_bridge_exists {W : Type} (g e q : Claim W) :
    (∃ b : Claim W, Sufficient g b q ∧ Supported g e b) ↔
      Entails (Joint g e) q := by
  constructor
  · rintro ⟨b, hb, he⟩
    exact evidence_transport g e b q hb he
  · intro h
    exact ⟨q, fun _ hw => hw.2, h⟩

theorem bridge_support_requires_no_target_assumption {W : Type}
    (g e q b : Claim W) (hs : Sufficient g b q)
    (hd : TargetDeleted g e q b) : Entails (Joint g e) q :=
  evidence_transport g e b q hs hd

theorem four_cells_imply_open_after_evidence {W : Type}
    (g e q : Claim W) (h : FourCells g e q) :
    OpenTarget (Joint g e) q :=
  ⟨h.1, h.2.1⟩

theorem four_cells_imply_open_without_evidence {W : Type}
    (g e q : Claim W) (h : FourCells g e q) :
    OpenTarget (Joint g (Neg e)) q :=
  ⟨h.2.2.1, h.2.2.2⟩

theorem four_cells_block_sufficient_bridge {W : Type}
    (g e q b : Claim W) (h : FourCells g e q)
    (hs : Sufficient g b q) : ¬ Supported g e b :=
  evidence_counter_blocks_bridge g e b q hs h.2.1

theorem supported_by_joint_evidence {W : Type}
    (g e f b q : Claim W) (hs : Sufficient g b q)
    (he : Supported g (Joint e f) b) :
    Entails (Joint g (Joint e f)) q :=
  evidence_transport g (Joint e f) b q hs he

theorem adding_evidence_preserves_support {W : Type}
    (g e f b : Claim W) (he : Supported g e b) :
    Supported g (Joint e f) b :=
  fun w hw => he w ⟨hw.1, hw.2.1⟩

-- Individually target-neutral evidence can jointly settle a target.
abbrev World := Bool × Bool

def G (_ : World) : Prop := True
def E (w : World) : Prop := w.1 = true
def F (w : World) : Prop := w.2 = true
-- Equivalence of two observations: every single observation has both
-- target-positive and target-negative completions.
def Q (w : World) : Prop := w.1 = w.2

theorem e_four_cells : FourCells G E Q := by
  refine ⟨⟨(true,true), ⟨⟨True.intro,rfl⟩,rfl⟩⟩,
    ⟨(true,false), ⟨⟨True.intro,rfl⟩,?_⟩⟩,
    ⟨(false,false), ⟨⟨True.intro,?_⟩,rfl⟩⟩,
    ⟨(false,true), ⟨⟨True.intro,?_⟩,?_⟩⟩⟩
  all_goals first | (change (true : Bool) ≠ false; decide) | (change (false : Bool) ≠ true; decide)

theorem f_four_cells : FourCells G F Q := by
  refine ⟨⟨(true,true), ⟨⟨True.intro,rfl⟩,rfl⟩⟩,
    ⟨(false,true), ⟨⟨True.intro,rfl⟩,?_⟩⟩,
    ⟨(false,false), ⟨⟨True.intro,?_⟩,rfl⟩⟩,
    ⟨(true,false), ⟨⟨True.intro,?_⟩,?_⟩⟩⟩
  all_goals first | (change (true : Bool) ≠ false; decide) | (change (false : Bool) ≠ true; decide)

theorem joint_evidence_live : Live (Joint G (Joint E F)) :=
  ⟨(true,true), ⟨True.intro,rfl,rfl⟩⟩

theorem joint_evidence_entails : Entails (Joint G (Joint E F)) Q := by
  intro w hw
  exact hw.2.1.trans hw.2.2.symm

theorem neither_evidence_alone_entails :
    ¬ Entails (Joint G E) Q ∧ ¬ Entails (Joint G F) Q := by
  constructor
  · intro h
    obtain ⟨w, hw, hn⟩ := e_four_cells.2.1
    exact hn (h w hw)
  · intro h
    obtain ⟨w, hw, hn⟩ := f_four_cells.2.1
    exact hn (h w hw)

theorem joint_evidence_is_strictly_stronger_than_target :
    ¬ Entails (Joint G Q) (Joint E F) := by
  intro h
  have hn : (false : Bool) ≠ true := by decide
  exact hn (h (false,false) ⟨True.intro,rfl⟩).1

theorem joint_support_without_target_assumption :
    FourCells G E Q ∧ FourCells G F Q ∧
      Live (Joint G (Joint E F)) ∧
      Entails (Joint G (Joint E F)) Q ∧
      ¬ Entails (Joint G Q) (Joint E F) :=
  ⟨e_four_cells, f_four_cells, joint_evidence_live,
    joint_evidence_entails, joint_evidence_is_strictly_stronger_than_target⟩

theorem target_assumption_can_fake_support :
    TargetAssisted G E Q Q ∧ ¬ TargetDeleted G E Q Q :=
  assisted_not_deleted_under_counter G E Q Q
    (fun _ hw => hw.2) (fun _ hw => hw.2) e_four_cells.2.1

end OIT.IndependentEvidenceAudit

#print axioms OIT.IndependentEvidenceAudit.evidence_transport
#print axioms OIT.IndependentEvidenceAudit.evidence_counter_blocks_bridge
#print axioms OIT.IndependentEvidenceAudit.evidence_counter_is_bridge_counter
#print axioms OIT.IndependentEvidenceAudit.deleted_implies_assisted
#print axioms OIT.IndependentEvidenceAudit.assisted_plus_negative_slice
#print axioms OIT.IndependentEvidenceAudit.exact_deletion_test
#print axioms OIT.IndependentEvidenceAudit.sufficient_assisted_iff_agreement
#print axioms OIT.IndependentEvidenceAudit.assisted_not_deleted_under_counter
#print axioms OIT.IndependentEvidenceAudit.negative_slice_forbids_bridge
#print axioms OIT.IndependentEvidenceAudit.exact_supported_bridge_exists
#print axioms OIT.IndependentEvidenceAudit.bridge_support_requires_no_target_assumption
#print axioms OIT.IndependentEvidenceAudit.four_cells_imply_open_after_evidence
#print axioms OIT.IndependentEvidenceAudit.four_cells_imply_open_without_evidence
#print axioms OIT.IndependentEvidenceAudit.four_cells_block_sufficient_bridge
#print axioms OIT.IndependentEvidenceAudit.supported_by_joint_evidence
#print axioms OIT.IndependentEvidenceAudit.adding_evidence_preserves_support
#print axioms OIT.IndependentEvidenceAudit.e_four_cells
#print axioms OIT.IndependentEvidenceAudit.f_four_cells
#print axioms OIT.IndependentEvidenceAudit.joint_evidence_live
#print axioms OIT.IndependentEvidenceAudit.joint_evidence_entails
#print axioms OIT.IndependentEvidenceAudit.neither_evidence_alone_entails
#print axioms OIT.IndependentEvidenceAudit.joint_evidence_is_strictly_stronger_than_target
#print axioms OIT.IndependentEvidenceAudit.joint_support_without_target_assumption
#print axioms OIT.IndependentEvidenceAudit.target_assumption_can_fake_support
#eval Lean.versionString
