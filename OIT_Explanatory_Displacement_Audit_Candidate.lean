import Mathlib

/-!
OIT — Explanatory Displacement Audit (candidate).

All claims are semantic predicates in the Lean metatheory. The object
logic is not enriched with second-order quantification. We distinguish
deriving a target from a bridge, and deriving that bridge from a
designated evidence class. The designation of evidence as independently
warranted is EXTERNAL to these definitions. Deductive non-support is
not a definition of causal explanation or epistemic justification.

The full burden contains ALL semantic consequences not entailed by
the evidence. Its exact inclusion criterion exposes a limitation of
that measure: among unsupported theories it orders deductive strength
in reverse, rather than independently measuring explanatory merit.
Restricted catalogues and non-deductive support are separate questions.
-/
namespace OIT.ExplanatoryDisplacementAudit

abbrev Claim (W : Type) := W → Prop

def Entails {W : Type} (g q : Claim W) : Prop :=
  ∀ w, g w → q w

def Joint {W : Type} (g b : Claim W) : Claim W :=
  fun w => g w ∧ b w

def Sat {W : Type} (g : Claim W) : Prop := ∃ w, g w

def Sufficient {W : Type} (g b u : Claim W) : Prop :=
  Entails (Joint g b) u

def Burden {W : Type} (g e : Claim W) : Set (Claim W) :=
  {q | Entails g q ∧ ¬ Entails e q}

def StrictSubset {W : Type} (s t : Set (Claim W)) : Prop :=
  s ⊆ t ∧ ¬ t ⊆ s

theorem entails_refl {W : Type} (g : Claim W) : Entails g g :=
  fun _ h => h

theorem entails_trans {W : Type} (g h q : Claim W)
    (a : Entails g h) (b : Entails h q) : Entails g q :=
  fun w hw => b w (a w hw)

theorem joint_left {W : Type} (g b : Claim W) : Entails (Joint g b) g :=
  fun _ h => h.1

theorem joint_right {W : Type} (g b : Claim W) : Entails (Joint g b) b :=
  fun _ h => h.2

theorem bridge_transport {W : Type} (g e b u : Claim W)
    (he : Entails e g) (hs : Sufficient g b u)
    (hb : Entails e b) : Entails e u :=
  fun w hw => hs w ⟨he w hw, hb w hw⟩

theorem unresolved_target_forces_unresolved_bridge {W : Type}
    (g e b u : Claim W) (he : Entails e g)
    (hs : Sufficient g b u) (hu : ¬ Entails e u) :
    ¬ Entails e b :=
  fun hb => hu (bridge_transport g e b u he hs hb)

theorem live_bridge_required {W : Type} (g b u : Claim W)
    (hs : Sufficient g b u) (hu : ¬ Entails g u) :
    ¬ Entails g b :=
  unresolved_target_forces_unresolved_bridge g g b u (entails_refl g) hs hu

-- Sufficient bridges may be jointly satisfiable with the base and
-- nevertheless unsupported. No appeal to explosion is necessary.
theorem live_unsupported_bridge {W : Type} (g e b u : Claim W)
    (he : Entails e g) (hs : Sufficient g b u)
    (hu : ¬ Entails e u) (hl : Sat (Joint g b)) :
    Sat (Joint g b) ∧ ¬ Entails e b ∧ Entails (Joint g b) u :=
  ⟨hl, unresolved_target_forces_unresolved_bridge g e b u he hs hu, hs⟩

theorem equivalent_bridge_support {W : Type} (g e b u : Claim W)
    (he : Entails e g) (hb : Sufficient g b u)
    (hu : Sufficient g u b) : Entails e b ↔ Entails e u :=
  ⟨bridge_transport g e b u he hb, bridge_transport g e u b he hu⟩

theorem burden_mem {W : Type} (g e q : Claim W) :
    q ∈ Burden g e ↔ Entails g q ∧ ¬ Entails e q :=
  Iff.rfl

theorem burden_empty_iff {W : Type} (g e : Claim W) :
    Burden g e = ∅ ↔ Entails e g := by
  constructor
  · intro hb
    classical
    by_contra h
    have hm : g ∈ Burden g e := ⟨entails_refl g, h⟩
    rw [hb] at hm
    exact hm
  · intro he
    ext q
    constructor
    · intro hq
      exact (hq.2 (entails_trans e g q he hq.1)).elim
    · intro hq
      exact hq.elim

theorem burden_mono_theory {W : Type} (g h e : Claim W)
    (hh : Entails h g) : Burden g e ⊆ Burden h e :=
  fun q hq => ⟨entails_trans h g q hh hq.1, hq.2⟩

theorem burden_antitone_evidence {W : Type} (g e f : Claim W)
    (hf : Entails f e) : Burden g f ⊆ Burden g e :=
  fun q hq => ⟨hq.1, fun he => hq.2 (entails_trans f e q hf he)⟩

-- Exact characterization of FULL semantic unsupported-consequence sets.
-- The reverse direction does not require any satisfiability assumption.
theorem exact_burden_inclusion {W : Type} (g h e : Claim W) :
    Burden g e ⊆ Burden h e ↔ Entails h g ∨ Entails e g := by
  constructor
  · intro hs
    classical
    by_cases he : Entails e g
    · exact Or.inr he
    · have hg : g ∈ Burden g e := ⟨entails_refl g, he⟩
      exact Or.inl (hs hg).1
  · rintro (hh | he)
    · exact burden_mono_theory g h e hh
    · intro q hq
      exact (hq.2 (entails_trans e g q he hq.1)).elim

theorem exact_strict_burden {W : Type} (g h e : Claim W) :
    StrictSubset (Burden g e) (Burden h e) ↔
      (Entails h g ∨ Entails e g) ∧
      ¬ (Entails g h ∨ Entails e h) := by
  constructor
  · intro hs
    exact ⟨(exact_burden_inclusion g h e).mp hs.1,
      fun h' => hs.2 ((exact_burden_inclusion h g e).mpr h')⟩
  · intro hs
    exact ⟨(exact_burden_inclusion g h e).mpr hs.1,
      fun h' => hs.2 ((exact_burden_inclusion h g e).mp h')⟩

theorem unsupported_comparison_is_reverse_entailment {W : Type}
    (g h e : Claim W) (hg : ¬ Entails e g) :
    Burden g e ⊆ Burden h e ↔ Entails h g := by
  constructor
  · intro hs
    exact ((exact_burden_inclusion g h e).mp hs).elim id
      (fun he => (hg he).elim)
  · exact burden_mono_theory g h e

theorem sufficient_bridge_no_smaller_full_burden {W : Type}
    (g e b u : Claim W) (hs : Sufficient g b u) :
    Burden (Joint g u) e ⊆ Burden (Joint g b) e :=
  burden_mono_theory _ _ e (fun w hw => ⟨hw.1, hs w hw⟩)

theorem exact_bridge_extra_burden {W : Type} (g e b u : Claim W)
    (hs : Sufficient g b u) :
    StrictSubset (Burden (Joint g u) e) (Burden (Joint g b) e) ↔
      ¬ Entails (Joint g u) (Joint g b) ∧ ¬ Entails e (Joint g b) := by
  constructor
  · intro h
    have hn := ((exact_strict_burden (Joint g u) (Joint g b) e).mp h).2
    exact ⟨fun h' => hn (Or.inl h'), fun h' => hn (Or.inr h')⟩
  · intro h
    apply (exact_strict_burden (Joint g u) (Joint g b) e).mpr
    exact ⟨Or.inl (fun w hw => ⟨hw.1, hs w hw⟩),
      fun h' => h'.elim h.1 h.2⟩

theorem equivalent_bridge_equal_burden {W : Type} (g e b u : Claim W)
    (hb : Sufficient g b u) (hu : Sufficient g u b) :
    Burden (Joint g u) e = Burden (Joint g b) e :=
  Set.Subset.antisymm (sufficient_bridge_no_smaller_full_burden g e b u hb)
    (sufficient_bridge_no_smaller_full_burden g e u b hu)

theorem supported_bridge_clears_full_burden {W : Type} (g e b u : Claim W)
    (he : Entails e g) (hb : Entails e b) (hs : Sufficient g b u) :
    Burden (Joint g b) e = ∅ ∧ Burden (Joint g u) e = ∅ :=
  ⟨(burden_empty_iff _ _).mpr (fun w hw => ⟨he w hw, hb w hw⟩),
    (burden_empty_iff _ _).mpr (fun w hw => ⟨he w hw, hs w ⟨he w hw, hb w hw⟩⟩)⟩

-- Two equally live sufficient bridges, with incompatible extra claims.
-- The names T and N are not assigned to real philosophical theories.
abbrev World := Bool × Bool

def E (_ : World) : Prop := True
def U (w : World) : Prop := w.1 = true
def L (w : World) : Prop := w.1 = true ∧ w.2 = false
def R (w : World) : Prop := w.1 = true ∧ w.2 = true

theorem left_sufficient : Sufficient E L U := fun _ h => h.2.1
theorem right_sufficient : Sufficient E R U := fun _ h => h.2.1

theorem left_sat : Sat (Joint E L) := ⟨(true, false), True.intro, rfl, rfl⟩
theorem right_sat : Sat (Joint E R) := ⟨(true, true), True.intro, rfl, rfl⟩

theorem target_unresolved : ¬ Entails E U := by
  intro h
  have he := h (false, false) True.intro
  change false = true at he
  cases he

theorem left_unresolved : ¬ Entails E L :=
  unresolved_target_forces_unresolved_bridge E E L U (entails_refl E)
    left_sufficient target_unresolved

theorem right_unresolved : ¬ Entails E R :=
  unresolved_target_forces_unresolved_bridge E E R U (entails_refl E)
    right_sufficient target_unresolved

theorem left_not_right : ¬ Entails L R := by
  intro h
  have he := (h (true, false) ⟨rfl, rfl⟩).2
  change false = true at he
  cases he

theorem right_not_left : ¬ Entails R L := by
  intro h
  have he := (h (true, true) ⟨rfl, rfl⟩).2
  change true = false at he
  cases he

theorem bridge_burdens_incomparable :
    ¬ Burden L E ⊆ Burden R E ∧ ¬ Burden R E ⊆ Burden L E :=
  ⟨fun h => ((exact_burden_inclusion L R E).mp h).elim right_not_left left_unresolved,
   fun h => ((exact_burden_inclusion R L E).mp h).elim left_not_right right_unresolved⟩

-- Same theories, different designated evidence: the comparison reverses.
-- E=L or E=R is illustrative only; independence is not established.
theorem left_evidence_strict :
    StrictSubset (Burden L L) (Burden R L) :=
  (exact_strict_burden L R L).mpr
    ⟨Or.inr (entails_refl L), fun h => h.elim left_not_right left_not_right⟩

theorem right_evidence_strict :
    StrictSubset (Burden R R) (Burden L R) :=
  (exact_strict_burden R L R).mpr
    ⟨Or.inr (entails_refl R), fun h => h.elim right_not_left right_not_left⟩

theorem evidence_reversal :
    Sat L ∧ Sat R ∧ StrictSubset (Burden L L) (Burden R L) ∧
      StrictSubset (Burden R R) (Burden L R) :=
  ⟨⟨(true, false), rfl, rfl⟩, ⟨(true, true), rfl, rfl⟩,
    left_evidence_strict, right_evidence_strict⟩

-- An evidence class with no models entails everything. Explicit
-- satisfiability checks are required before interpreting empty burden.
theorem inconsistent_evidence_empty_burden {W : Type} (g e : Claim W)
    (hn : ¬ Sat e) : Burden g e = ∅ :=
  (burden_empty_iff g e).mpr (fun w hw => (hn ⟨w, hw⟩).elim)

end OIT.ExplanatoryDisplacementAudit

#print axioms OIT.ExplanatoryDisplacementAudit.entails_refl
#print axioms OIT.ExplanatoryDisplacementAudit.entails_trans
#print axioms OIT.ExplanatoryDisplacementAudit.joint_left
#print axioms OIT.ExplanatoryDisplacementAudit.joint_right
#print axioms OIT.ExplanatoryDisplacementAudit.bridge_transport
#print axioms OIT.ExplanatoryDisplacementAudit.unresolved_target_forces_unresolved_bridge
#print axioms OIT.ExplanatoryDisplacementAudit.live_bridge_required
#print axioms OIT.ExplanatoryDisplacementAudit.live_unsupported_bridge
#print axioms OIT.ExplanatoryDisplacementAudit.equivalent_bridge_support
#print axioms OIT.ExplanatoryDisplacementAudit.burden_mem
#print axioms OIT.ExplanatoryDisplacementAudit.burden_empty_iff
#print axioms OIT.ExplanatoryDisplacementAudit.burden_mono_theory
#print axioms OIT.ExplanatoryDisplacementAudit.burden_antitone_evidence
#print axioms OIT.ExplanatoryDisplacementAudit.exact_burden_inclusion
#print axioms OIT.ExplanatoryDisplacementAudit.exact_strict_burden
#print axioms OIT.ExplanatoryDisplacementAudit.unsupported_comparison_is_reverse_entailment
#print axioms OIT.ExplanatoryDisplacementAudit.sufficient_bridge_no_smaller_full_burden
#print axioms OIT.ExplanatoryDisplacementAudit.exact_bridge_extra_burden
#print axioms OIT.ExplanatoryDisplacementAudit.equivalent_bridge_equal_burden
#print axioms OIT.ExplanatoryDisplacementAudit.supported_bridge_clears_full_burden
#print axioms OIT.ExplanatoryDisplacementAudit.left_sufficient
#print axioms OIT.ExplanatoryDisplacementAudit.right_sufficient
#print axioms OIT.ExplanatoryDisplacementAudit.left_sat
#print axioms OIT.ExplanatoryDisplacementAudit.right_sat
#print axioms OIT.ExplanatoryDisplacementAudit.target_unresolved
#print axioms OIT.ExplanatoryDisplacementAudit.left_unresolved
#print axioms OIT.ExplanatoryDisplacementAudit.right_unresolved
#print axioms OIT.ExplanatoryDisplacementAudit.left_not_right
#print axioms OIT.ExplanatoryDisplacementAudit.right_not_left
#print axioms OIT.ExplanatoryDisplacementAudit.bridge_burdens_incomparable
#print axioms OIT.ExplanatoryDisplacementAudit.left_evidence_strict
#print axioms OIT.ExplanatoryDisplacementAudit.right_evidence_strict
#print axioms OIT.ExplanatoryDisplacementAudit.evidence_reversal
#print axioms OIT.ExplanatoryDisplacementAudit.inconsistent_evidence_empty_burden
#eval Lean.versionString
