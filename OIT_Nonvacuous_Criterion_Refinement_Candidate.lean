import Mathlib

/-!
OIT — Nonvacuous Criterion Refinement Audit.
Semantic metatheory: acceptance is relative to the specified admissible
criteria and their model classes. No claim of universal epistemic adequacy.
-/
namespace OIT.NonvacuousCriterionRefinement

abbrev Claim (W : Type) := W → Prop
def Entails {W : Type} (g q : Claim W) : Prop := ∀ w, g w → q w
def Sat {W : Type} (g : Claim W) : Prop := ∃ w, g w
def Envelope {C W : Type} (a : C → Prop) (g : C → Claim W) : Claim W :=
  fun w => ∃ c, a c ∧ g c w
def Robust {C W : Type} (a : C → Prop) (g : C → Claim W) (q : Claim W) : Prop :=
  ∀ c, a c → Entails (g c) q
def Live {C W : Type} (a : C → Prop) (g : C → Claim W) : C → Prop :=
  fun c => a c ∧ Sat (g c)
def Adequate {C W : Type} (a : C → Prop) (g : C → Claim W) : Prop :=
  (∃ c, a c) ∧ ∀ c, a c → Sat (g c)
def Open {W : Type} (g q : Claim W) : Prop :=
  (∃ w, g w ∧ q w) ∧ (∃ w, g w ∧ ¬ q w)
def Included {W : Type} (h g : Claim W) : Prop := ∀ w, h w → g w

theorem envelope_live_exact {C W : Type} (a : C → Prop) (g : C → Claim W) :
    ∀ w, Envelope a g w ↔ Envelope (Live a g) g w := by
  intro w
  constructor
  · rintro ⟨c, hc, hw⟩
    exact ⟨c, ⟨hc, ⟨w, hw⟩⟩, hw⟩
  · rintro ⟨c, hc, hw⟩
    exact ⟨c, hc.1, hw⟩

theorem robust_live_exact {C W : Type} (a : C → Prop) (g : C → Claim W)
    (q : Claim W) : Robust a g q ↔ Robust (Live a g) g q := by
  constructor
  · intro h c hc
    exact h c hc.1
  · intro h c hc w hw
    exact h c ⟨hc, ⟨w, hw⟩⟩ w hw

theorem envelope_sat_exact {C W : Type} (a : C → Prop) (g : C → Claim W) :
    Sat (Envelope a g) ↔ ∃ c, Live a g c := by
  constructor
  · rintro ⟨w, c, hc, hw⟩
    exact ⟨c, hc, ⟨w, hw⟩⟩
  · rintro ⟨c, hc, w, hw⟩
    exact ⟨w, c, hc, hw⟩

theorem live_adequate_of_sat {C W : Type} (a : C → Prop) (g : C → Claim W)
    (h : Sat (Envelope a g)) : Adequate (Live a g) g :=
  ⟨(envelope_sat_exact a g).mp h, fun _ hc => hc.2⟩

theorem adequate_envelope_sat {C W : Type} (a : C → Prop) (g : C → Claim W)
    (h : Adequate a g) : Sat (Envelope a g) := by
  obtain ⟨c, hc⟩ := h.1
  exact (envelope_sat_exact a g).mpr ⟨c, hc, h.2 c hc⟩

theorem bilateral_robust_iff_empty {C W : Type} (a : C → Prop)
    (g : C → Claim W) (q : Claim W) :
    (Robust a g q ∧ Robust a g (fun w => ¬ q w)) ↔ ¬ Sat (Envelope a g) := by
  constructor
  · rintro ⟨hp, hn⟩ ⟨w, c, hc, hw⟩
    exact hn c hc w hw (hp c hc w hw)
  · intro h
    constructor
    · intro c hc w hw
      exact False.elim (h ⟨w, c, hc, hw⟩)
    · intro c hc w hw
      exact False.elim (h ⟨w, c, hc, hw⟩)

theorem adequate_excludes_bilateral {C W : Type} (a : C → Prop)
    (g : C → Claim W) (q : Claim W) (h : Adequate a g) :
    ¬ (Robust a g q ∧ Robust a g (fun w => ¬ q w)) :=
  fun hb => (bilateral_robust_iff_empty a g q).mp hb (adequate_envelope_sat a g h)

theorem robust_exact {C W : Type} (a : C → Prop) (g : C → Claim W)
    (q : Claim W) : Robust a g q ↔ Entails (Envelope a g) q := by
  constructor
  · rintro h w ⟨c, hc, hw⟩
    exact h c hc w hw
  · intro h c hc w hw
    exact h w ⟨c, hc, hw⟩

theorem refinement_preserves_robust {C D W : Type} (a : C → Prop)
    (g : C → Claim W) (b : D → Prop) (h : D → Claim W) (q : Claim W)
    (hi : Included (Envelope b h) (Envelope a g)) (hr : Robust a g q) :
    Robust b h q := by
  apply (robust_exact b h q).mpr
  intro w hw
  exact (robust_exact a g q).mp hr w (hi w hw)

theorem all_target_transfer_exact {C D W : Type} (a : C → Prop)
    (g : C → Claim W) (b : D → Prop) (h : D → Claim W) :
    (∀ q : Claim W, Robust a g q → Robust b h q) ↔
      Included (Envelope b h) (Envelope a g) := by
  constructor
  · intro ht
    have hr : Robust a g (Envelope a g) := fun c hc w hw => ⟨c, hc, hw⟩
    exact (robust_exact b h (Envelope a g)).mp (ht _ hr)
  · intro hi q hr
    exact refinement_preserves_robust a g b h q hi hr

theorem all_target_agreement_exact {C D W : Type} (a : C → Prop)
    (g : C → Claim W) (b : D → Prop) (h : D → Claim W) :
    (∀ q : Claim W, Robust a g q ↔ Robust b h q) ↔
      (∀ w, Envelope a g w ↔ Envelope b h w) := by
  constructor
  · intro he
    have hba := (all_target_transfer_exact a g b h).mp (fun q => (he q).mp)
    have hab := (all_target_transfer_exact b h a g).mp (fun q => (he q).mpr)
    exact fun w => ⟨hab w, hba w⟩
  · intro he q
    constructor
    · exact refinement_preserves_robust a g b h q (fun w => (he w).mpr)
    · exact refinement_preserves_robust b h a g q (fun w => (he w).mp)

theorem open_exact {C W : Type} (a : C → Prop) (g : C → Claim W)
    (q : Claim W) : Open (Envelope a g) q ↔
      (¬ Robust a g q ∧ ¬ Robust a g (fun w => ¬ q w)) := by
  classical
  constructor
  · rintro ⟨⟨x, ⟨cx, hcx, hx⟩, hpx⟩, ⟨y, ⟨cy, hcy, hy⟩, hny⟩⟩
    exact ⟨fun hp => hny (hp cy hcy y hy), fun hn => hn cx hcx x hx hpx⟩
  · rintro ⟨hp, hn⟩
    constructor
    · by_contra he
      apply hn
      intro c hc w hw hq
      exact he ⟨w, ⟨c, hc, hw⟩, hq⟩
    · by_contra he
      apply hp
      intro c hc w hw
      by_contra hq
      exact he ⟨w, ⟨c, hc, hw⟩, hq⟩

def All (_ : Bool) : Prop := True
def OnlyTrue (c : Bool) : Prop := c = true
def OnlyFalse (c : Bool) : Prop := c = false
def Split (c w : Bool) : Prop := w = c
def Target (w : Bool) : Prop := w = true

theorem all_adequate : Adequate All Split :=
  ⟨⟨true, True.intro⟩, fun c _ => ⟨c, rfl⟩⟩

theorem true_adequate : Adequate OnlyTrue Split :=
  ⟨⟨true, rfl⟩, fun c _ => ⟨c, rfl⟩⟩

theorem false_adequate : Adequate OnlyFalse Split :=
  ⟨⟨false, rfl⟩, fun c _ => ⟨c, rfl⟩⟩

theorem full_open : Open (Envelope All Split) Target :=
  ⟨⟨true, ⟨true, True.intro, rfl⟩, rfl⟩,
   ⟨false, ⟨false, True.intro, rfl⟩, by change (false : Bool) ≠ true; decide⟩⟩

theorem true_robust : Robust OnlyTrue Split Target := by
  intro c hc w hw
  exact hw.trans hc

theorem false_robust : Robust OnlyFalse Split (fun w => ¬ Target w) := by
  intro c hc w hw hq
  change c = false at hc
  change w = c at hw
  change w = true at hq
  exact (by decide : (false : Bool) ≠ true) ((hw.trans hc).symm.trans hq)

theorem true_refinement : Included (Envelope OnlyTrue Split) (Envelope All Split) := by
  rintro w ⟨c, _, hw⟩
  exact ⟨c, True.intro, hw⟩

theorem false_refinement : Included (Envelope OnlyFalse Split) (Envelope All Split) := by
  rintro w ⟨c, _, hw⟩
  exact ⟨c, True.intro, hw⟩

theorem opposite_adequate_refinements :
    Adequate All Split ∧ Open (Envelope All Split) Target ∧
    Adequate OnlyTrue Split ∧ Adequate OnlyFalse Split ∧
    Included (Envelope OnlyTrue Split) (Envelope All Split) ∧
    Included (Envelope OnlyFalse Split) (Envelope All Split) ∧
    Robust OnlyTrue Split Target ∧ Robust OnlyFalse Split (fun w => ¬ Target w) :=
  ⟨all_adequate, full_open, true_adequate, false_adequate,
   true_refinement, false_refinement, true_robust, false_robust⟩

end OIT.NonvacuousCriterionRefinement

#print axioms OIT.NonvacuousCriterionRefinement.envelope_live_exact
#print axioms OIT.NonvacuousCriterionRefinement.robust_live_exact
#print axioms OIT.NonvacuousCriterionRefinement.envelope_sat_exact
#print axioms OIT.NonvacuousCriterionRefinement.live_adequate_of_sat
#print axioms OIT.NonvacuousCriterionRefinement.adequate_envelope_sat
#print axioms OIT.NonvacuousCriterionRefinement.bilateral_robust_iff_empty
#print axioms OIT.NonvacuousCriterionRefinement.adequate_excludes_bilateral
#print axioms OIT.NonvacuousCriterionRefinement.robust_exact
#print axioms OIT.NonvacuousCriterionRefinement.refinement_preserves_robust
#print axioms OIT.NonvacuousCriterionRefinement.all_target_transfer_exact
#print axioms OIT.NonvacuousCriterionRefinement.all_target_agreement_exact
#print axioms OIT.NonvacuousCriterionRefinement.open_exact
#print axioms OIT.NonvacuousCriterionRefinement.all_adequate
#print axioms OIT.NonvacuousCriterionRefinement.true_adequate
#print axioms OIT.NonvacuousCriterionRefinement.false_adequate
#print axioms OIT.NonvacuousCriterionRefinement.full_open
#print axioms OIT.NonvacuousCriterionRefinement.true_robust
#print axioms OIT.NonvacuousCriterionRefinement.false_robust
#print axioms OIT.NonvacuousCriterionRefinement.true_refinement
#print axioms OIT.NonvacuousCriterionRefinement.false_refinement
#print axioms OIT.NonvacuousCriterionRefinement.opposite_adequate_refinements
#eval Lean.versionString
