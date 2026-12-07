import Mathlib

/-!
OIT — Symmetry Justification Audit.
Evidence is represented by a fixed family of observations. Preservation of
observations is distinguished from completeness of the permitted relation.
Maximality is a conditional criterion, not a theorem of epistemic obligation.
The predicates and relation quantifiers are metatheoretic, not object-language FOL.
-/
namespace OIT.SymmetryJustificationAudit

abbrev Claim (W : Type) := W → Prop
abbrev Rel (W : Type) := W → W → Prop
abbrev Obs (W I : Type) := I → W → Prop

def Agree {W I : Type} (e : Obs W I) : Rel W :=
  fun x y => ∀ i, e i x ↔ e i y

def Preserves {W I : Type} (e : Obs W I) (r : Rel W) : Prop :=
  ∀ x y, r x y → Agree e x y

def Complete {W I : Type} (e : Obs W I) (r : Rel W) : Prop :=
  ∀ x y, Agree e x y → r x y

def Neutral {W : Type} (r : Rel W) (s : Claim W) : Prop :=
  ∀ x y, r x y → s x → s y

def Selection {W : Type} (r : Rel W) (g q s : Claim W) : Prop :=
  (∃ x, s x) ∧ (∀ x, s x → g x) ∧ Neutral r s ∧ (∀ x, s x → q x)

def Identity {W : Type} : Rel W := fun x y => x = y

def Indeterminate {W : Type} (g q : Claim W) : Prop :=
  (∃ x, g x ∧ q x) ∧ (∃ x, g x ∧ ¬ q x)

theorem agree_refl {W I : Type} (e : Obs W I) (x : W) :
    Agree e x x := fun _ => Iff.rfl

theorem agree_symm {W I : Type} (e : Obs W I) (x y : W)
    (h : Agree e x y) : Agree e y x := fun i => (h i).symm

theorem agree_trans {W I : Type} (e : Obs W I) (x y z : W)
    (h : Agree e x y) (k : Agree e y z) : Agree e x z :=
  fun i => (h i).trans (k i)

theorem canonical_preserves {W I : Type} (e : Obs W I) :
    Preserves e (Agree e) := fun _ _ h => h

theorem canonical_complete {W I : Type} (e : Obs W I) :
    Complete e (Agree e) := fun _ _ h => h

theorem identity_preserves {W I : Type} (e : Obs W I) :
    Preserves e Identity := by
  intro x y h
  change x = y at h
  subst y
  exact agree_refl e x

theorem exact_relation {W I : Type} (e : Obs W I) (r : Rel W) :
    (Preserves e r ∧ Complete e r) ↔ (∀ x y, r x y ↔ Agree e x y) := by
  constructor
  · intro h x y
    exact ⟨h.1 x y, h.2 x y⟩
  · intro h
    exact ⟨fun x y => (h x y).mp, fun x y => (h x y).mpr⟩

theorem maximal_preserver {W I : Type} (e : Obs W I) (r : Rel W) :
    (Preserves e r ∧ (∀ t : Rel W, Preserves e t → ∀ x y, t x y → r x y)) ↔
      (Preserves e r ∧ Complete e r) := by
  constructor
  · intro h
    exact ⟨h.1, h.2 (Agree e) (canonical_preserves e)⟩
  · intro h
    exact ⟨h.1, fun t ht x y hxy => h.2 x y (ht x y hxy)⟩

theorem complete_unique {W I : Type} (e : Obs W I) (r t : Rel W)
    (hr : Preserves e r ∧ Complete e r) (ht : Preserves e t ∧ Complete e t) :
    ∀ x y, r x y ↔ t x y :=
  fun x y => ⟨fun h => ht.2 x y (hr.1 x y h),
    fun h => hr.2 x y (ht.1 x y h)⟩

theorem canonical_neutral_for_all {W I : Type} (e : Obs W I) (s : Claim W) :
    Neutral (Agree e) s ↔ ∀ r : Rel W, Preserves e r → Neutral r s := by
  constructor
  · intro h r hr x y hxy hx
    exact h x y (hr x y hxy) hx
  · intro h
    exact h (Agree e) (canonical_preserves e)

theorem canonical_selection_for_all {W I : Type} (e : Obs W I)
    (g q s : Claim W) :
    Selection (Agree e) g q s ↔
      ∀ r : Rel W, Preserves e r → Selection r g q s := by
  constructor
  · intro h r hr
    exact ⟨h.1, h.2.1, (canonical_neutral_for_all e s).mp h.2.2.1 r hr, h.2.2.2⟩
  · intro h
    exact h (Agree e) (canonical_preserves e)

theorem omitted_edge_witness {W I : Type} (e : Obs W I) (r : Rel W)
    (hr : ∀ x, r x x) (ht : ∀ x y z, r x y → r y z → r x z)
    (x y : W) (hxy : Agree e x y) (hn : ¬ r x y) :
    ∃ s : Claim W, Neutral r s ∧ ¬ Neutral (Agree e) s := by
  refine ⟨fun z => r x z, ?_, ?_⟩
  · exact fun a b hab ha => ht x a b ha hab
  · intro h
    exact hn (h x y hxy (hr x))

theorem completeness_from_neutral_tests {W I : Type} (e : Obs W I) (r : Rel W)
    (hr : ∀ x, r x x) (ht : ∀ x y z, r x y → r y z → r x z)
    (h : ∀ s : Claim W, Neutral r s → Neutral (Agree e) s) :
    Complete e r := by
  intro x y hxy
  have hN : Neutral r (fun z => r x z) := fun a b hab ha => ht x a b ha hab
  exact h (fun z => r x z) hN x y hxy (hr x)

theorem exact_neutral_equivalence {W I : Type} (e : Obs W I) (r : Rel W)
    (hp : Preserves e r) (hr : ∀ x, r x x)
    (ht : ∀ x y z, r x y → r y z → r x z) :
    Complete e r ↔ (∀ s : Claim W, Neutral r s ↔ Neutral (Agree e) s) := by
  constructor
  · intro hc s
    exact ⟨fun h x y hxy hx => h x y (hc x y hxy) hx,
      fun h x y hxy hx => h x y (hp x y hxy) hx⟩
  · intro h
    exact completeness_from_neutral_tests e r hr ht (fun s => (h s).mp)

theorem canonical_orbit_selection {W I : Type} (e : Obs W I) (g q : Claim W) :
    (∃ s : Claim W, Selection (Agree e) g q s) ↔
      ∃ x, ∀ y, Agree e x y → g y ∧ q y := by
  constructor
  · rintro ⟨s, h⟩
    obtain ⟨x, hx⟩ := h.1
    refine ⟨x, ?_⟩
    intro y hy
    have hs := h.2.2.1 x y hy hx
    exact ⟨h.2.1 y hs, h.2.2.2 y hs⟩
  · rintro ⟨x, h⟩
    refine ⟨Agree e x, ⟨⟨x, agree_refl e x⟩, ?_, ?_, ?_⟩⟩
    · exact fun y hy => (h y hy).1
    · exact fun a b hab ha => agree_trans e x a b ha hab
    · exact fun y hy => (h y hy).2

theorem evidence_mixing_blocks {W I : Type} (e : Obs W I) (g q : Claim W)
    (h : ∀ x, g x → ∃ y, Agree e x y ∧ ¬ q y) :
    ¬ ∃ s : Claim W, Selection (Agree e) g q s := by
  intro hs
  obtain ⟨x, hx⟩ := (canonical_orbit_selection e g q).mp hs
  obtain ⟨y, hy, hn⟩ := h x (hx x (agree_refl e x)).1
  exact hn (hx y hy).2

theorem same_evidence_different_outcome {W I : Type} (e : Obs W I)
    (g q : Claim W) (hl : ∃ x, g x ∧ q x)
    (hm : ∀ x, g x → ∃ y, Agree e x y ∧ ¬ q y) :
    (∃ s : Claim W, Selection Identity g q s) ∧
      ¬ (∃ s : Claim W, Selection (Agree e) g q s) := by
  refine ⟨?_, evidence_mixing_blocks e g q hm⟩
  refine ⟨fun x => g x ∧ q x, ⟨hl, fun _ h => h.1, ?_, fun _ h => h.2⟩⟩
  intro x y hxy hx
  change x = y at hxy
  exact hxy ▸ hx

theorem strengthening_evidence_shrinks_agreement {W I J : Type}
    (e : Obs W I) (f : Obs W J) (h : ∀ i, ∃ j, ∀ x, e i x ↔ f j x) :
    ∀ x y, Agree f x y → Agree e x y := by
  intro x y hxy i
  obtain ⟨j, hj⟩ := h i
  exact (hj x).trans ((hxy j).trans (hj y).symm)

theorem stronger_evidence_preserves_selection {W I J : Type}
    (e : Obs W I) (f : Obs W J) (g q s : Claim W)
    (h : ∀ i, ∃ j, ∀ x, e i x ↔ f j x)
    (hs : Selection (Agree e) g q s) : Selection (Agree f) g q s :=
  ⟨hs.1, hs.2.1, fun x y hxy hx =>
    hs.2.2.1 x y (strengthening_evidence_shrinks_agreement e f h x y hxy) hx,
    hs.2.2.2⟩

-- Explicit finite witness: both policies preserve the same observations,
-- even when the observations distinguish some worlds.
abbrev World := Bool × Bool
def Evidence : Obs World Unit := fun _ x => x.1 = true
def All : Claim World := fun _ => True
def Target : Claim World := fun x => x.2 = true

theorem evidence_omits_target : ∃ x y : World,
    Agree Evidence x y ∧ Target x ∧ ¬ Target y := by
  refine ⟨(true,true), (true,false), ?_, rfl, ?_⟩
  · intro i
    exact Iff.rfl
  · change (false : Bool) ≠ true
    decide

theorem evidence_not_constant : ∃ x y : World, ¬ Agree Evidence x y := by
  refine ⟨(true,true), (false,true), ?_⟩
  intro h
  have hf := (h ()).mp (show Evidence () (true,true) from rfl)
  change false = true at hf
  cases hf

theorem finite_open : Indeterminate All Target :=
  ⟨⟨(true,true), True.intro, rfl⟩,
    ⟨(true,false), True.intro, by change (false : Bool) ≠ true; decide⟩⟩

theorem finite_mixing : ∀ x, All x → ∃ y, Agree Evidence x y ∧ ¬ Target y := by
  intro x _
  refine ⟨(x.1,false), ?_, ?_⟩
  · intro i
    exact Iff.rfl
  · change (false : Bool) ≠ true
    decide

theorem finite_policy_gap :
    (∃ s : Claim World, Selection Identity All Target s) ∧
      ¬ (∃ s : Claim World, Selection (Agree Evidence) All Target s) :=
  same_evidence_different_outcome Evidence All Target finite_open.1 finite_mixing

theorem finite_identity_incomplete : ¬ Complete Evidence Identity := by
  intro h
  have he : Agree Evidence (true,true) (true,false) := fun _ => Iff.rfl
  have hi := h (true,true) (true,false) he
  change ((true,true) : World) = (true,false) at hi
  have hf := congrArg Prod.snd hi
  change true = false at hf
  cases hf

end OIT.SymmetryJustificationAudit

#print axioms OIT.SymmetryJustificationAudit.agree_refl
#print axioms OIT.SymmetryJustificationAudit.agree_symm
#print axioms OIT.SymmetryJustificationAudit.agree_trans
#print axioms OIT.SymmetryJustificationAudit.canonical_preserves
#print axioms OIT.SymmetryJustificationAudit.canonical_complete
#print axioms OIT.SymmetryJustificationAudit.identity_preserves
#print axioms OIT.SymmetryJustificationAudit.exact_relation
#print axioms OIT.SymmetryJustificationAudit.maximal_preserver
#print axioms OIT.SymmetryJustificationAudit.complete_unique
#print axioms OIT.SymmetryJustificationAudit.canonical_neutral_for_all
#print axioms OIT.SymmetryJustificationAudit.canonical_selection_for_all
#print axioms OIT.SymmetryJustificationAudit.omitted_edge_witness
#print axioms OIT.SymmetryJustificationAudit.completeness_from_neutral_tests
#print axioms OIT.SymmetryJustificationAudit.exact_neutral_equivalence
#print axioms OIT.SymmetryJustificationAudit.canonical_orbit_selection
#print axioms OIT.SymmetryJustificationAudit.evidence_mixing_blocks
#print axioms OIT.SymmetryJustificationAudit.same_evidence_different_outcome
#print axioms OIT.SymmetryJustificationAudit.strengthening_evidence_shrinks_agreement
#print axioms OIT.SymmetryJustificationAudit.stronger_evidence_preserves_selection
#print axioms OIT.SymmetryJustificationAudit.evidence_omits_target
#print axioms OIT.SymmetryJustificationAudit.evidence_not_constant
#print axioms OIT.SymmetryJustificationAudit.finite_open
#print axioms OIT.SymmetryJustificationAudit.finite_mixing
#print axioms OIT.SymmetryJustificationAudit.finite_policy_gap
#print axioms OIT.SymmetryJustificationAudit.finite_identity_incomplete
#eval Lean.versionString
