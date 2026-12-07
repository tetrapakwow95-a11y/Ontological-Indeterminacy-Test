import Mathlib

/-!
OIT — Central Meta-Theorem (semantic metatheory).
A criterion is eligible only when admitted and finitely grounded in
explicitly supplied anchors. A nonempty selection must respect the
specified evidence equivalence on eligible criteria. Deductive
acceptance is sound relative to every selected criterion's model class.

The theorem does not establish that every philosophical justification
is finite, that the anchors are independently warranted in reality,
or that all metaphysical theories satisfy the countermodel hypotheses.
Quantification over arbitrary predicates is metatheoretic, not an
object-language first-order quantifier.
-/
namespace OIT.CentralMetaTheorem

abbrev Claim (W : Type) := W → Prop
abbrev Policy (W : Type) := Claim W → Prop

def Entails {W : Type} (g q : Claim W) : Prop := ∀ w, g w → q w
def Sat {W : Type} (g : Claim W) : Prop := ∃ w, g w
def Sound {W : Type} (g : Claim W) (p : Policy W) : Prop :=
  ∀ q, p q → Entails g q

inductive Grounded {C : Type} (j : C → C → Prop) (a : C → Prop) : C → Prop
  | anchor (c : C) : a c → Grounded j a c
  | step (c k : C) : j k c → Grounded j a k → Grounded j a c

def Eligible {C W : Type} (j : C → C → Prop) (a b : C → Prop)
    (g : C → Claim W) (c : C) : Prop :=
  b c ∧ Grounded j a c ∧ Sat (g c)

def Agree {C I : Type} (e : I → C → Prop) (v : I → Prop) (c d : C) : Prop :=
  ∀ i, v i → (e i c ↔ e i d)

def Choice {C I : Type} (e : I → C → Prop) (v : I → Prop)
    (b s : C → Prop) : Prop :=
  (∃ c, b c ∧ s c) ∧
    ∀ c d, b c → b d → Agree e v c d → (s c ↔ s d)

def Accepts {C W : Type} (b s : C → Prop) (g : C → Claim W)
    (p : Policy W) (q : Claim W) : Prop :=
  p q ∧ ∀ c, b c → s c → Sound (g c) p

def Licensed {C I W : Type} (e : I → C → Prop) (v : I → Prop)
    (b : C → Prop) (g : C → Claim W) (q : Claim W) : Prop :=
  ∃ s : C → Prop, ∃ p : Policy W, Choice e v b s ∧ Accepts b s g p q

def Mixed {C I W : Type} (e : I → C → Prop) (v : I → Prop)
    (b : C → Prop) (g : C → Claim W) (q : Claim W) : Prop :=
  ∀ c, b c →
    (∃ d w, b d ∧ Agree e v c d ∧ g d w ∧ q w) ∧
    (∃ d w, b d ∧ Agree e v c d ∧ g d w ∧ ¬ q w)

def Fiber {C I : Type} (e : I → C → Prop) (v : I → Prop) (c : C) : C → Prop :=
  fun d => Agree e v c d

theorem grounded_anchor_exists {C : Type} (j : C → C → Prop) (a : C → Prop)
    (c : C) (h : Grounded j a c) : ∃ k, a k := by
  induction h with
  | anchor x hx => exact ⟨x, hx⟩
  | step _ _ _ _ ih => exact ih

theorem fiber_choice {C I : Type} (e : I → C → Prop) (v : I → Prop)
    (b : C → Prop) (c : C) (hc : b c) : Choice e v b (Fiber e v c) := by
  refine ⟨⟨c, hc, fun _ _ => Iff.rfl⟩, ?_⟩
  intro x y _ _ h
  constructor
  · intro hx i hi
    exact (hx i hi).trans (h i hi)
  · intro hy i hi
    exact (hy i hi).trans (h i hi).symm

theorem licensed_exact {C I W : Type} (e : I → C → Prop) (v : I → Prop)
    (b : C → Prop) (g : C → Claim W) (q : Claim W) :
    Licensed e v b g q ↔
      ∃ c, b c ∧ ∀ d, b d → Agree e v c d → Entails (g d) q := by
  constructor
  · rintro ⟨s, p, ⟨⟨c, hc, hs⟩, hn⟩, hp, hsound⟩
    exact ⟨c, hc, fun d hd he => hsound d hd ((hn c d hc hd he).mp hs) q hp⟩
  · rintro ⟨c, hc, h⟩
    let s : C → Prop := Fiber e v c
    let p : Policy W := fun r => ∀ d, b d → s d → Entails (g d) r
    refine ⟨s, p, fiber_choice e v b c hc, ?_, ?_⟩
    · exact h
    · intro d hd hs r hr
      exact hr d hd hs

theorem unlicensed_exact {C I W : Type} (e : I → C → Prop) (v : I → Prop)
    (b : C → Prop) (g : C → Claim W) (q : Claim W) :
    ¬ Licensed e v b g q ↔
      ∀ c, b c → ∃ d w, b d ∧ Agree e v c d ∧ g d w ∧ ¬ q w := by
  classical
  constructor
  · intro hn c hc
    by_contra he
    apply hn
    apply (licensed_exact e v b g q).mpr
    refine ⟨c, hc, ?_⟩
    intro d hd ha w hw
    by_contra hq
    exact he ⟨d, w, hd, ha, hw, hq⟩
  · intro h hl
    obtain ⟨c, hc, hp⟩ := (licensed_exact e v b g q).mp hl
    obtain ⟨d, w, hd, he, hw, hn⟩ := h c hc
    exact hn (hp d hd he w hw)

theorem bilateral_exact {C I W : Type} (e : I → C → Prop) (v : I → Prop)
    (b : C → Prop) (g : C → Claim W) (q : Claim W) :
    (¬ Licensed e v b g q ∧ ¬ Licensed e v b g (fun w => ¬ q w)) ↔
      Mixed e v b g q := by
  classical
  constructor
  · intro h c hc
    obtain ⟨d, w, hd, he, hw, hn⟩ :=
      (unlicensed_exact e v b g (fun w => ¬ q w)).mp h.2 c hc
    exact ⟨⟨d, w, hd, he, hw, Classical.byContradiction hn⟩,
      (unlicensed_exact e v b g q).mp h.1 c hc⟩
  · intro h
    constructor
    · exact (unlicensed_exact e v b g q).mpr (fun c hc => (h c hc).2)
    · apply (unlicensed_exact e v b g (fun w => ¬ q w)).mpr
      intro c hc
      obtain ⟨d, w, hd, he, hw, hq⟩ := (h c hc).1
      exact ⟨d, w, hd, he, hw, fun hn => hn hq⟩

theorem choice_has_live_world {C I W : Type} (e : I → C → Prop) (v : I → Prop)
    (j : C → C → Prop) (a b : C → Prop) (g : C → Claim W)
    (s : C → Prop) (h : Choice e v (Eligible j a b g) s) :
    ∃ c w, Eligible j a b g c ∧ s c ∧ g c w := by
  obtain ⟨c, hc, hs⟩ := h.1
  obtain ⟨w, hw⟩ := hc.2.2
  exact ⟨c, w, hc, hs, hw⟩

theorem licensed_requires_anchor {C I W : Type} (e : I → C → Prop) (v : I → Prop)
    (j : C → C → Prop) (a b : C → Prop) (g : C → Claim W)
    (q : Claim W) (h : Licensed e v (Eligible j a b g) g q) :
    ∃ k, a k := by
  obtain ⟨c, hc, _⟩ := (licensed_exact e v (Eligible j a b g) g q).mp h
  exact grounded_anchor_exists j a c hc.2.1

theorem no_anchors_no_license {C I W : Type} (e : I → C → Prop) (v : I → Prop)
    (j : C → C → Prop) (a b : C → Prop) (g : C → Claim W)
    (q : Claim W) (ha : ∀ c, ¬ a c) :
    ¬ Licensed e v (Eligible j a b g) g q := by
  intro h
  obtain ⟨k, hk⟩ := licensed_requires_anchor e v j a b g q h
  exact ha k hk

-- Central result: nonempty eligible criteria plus mixed evidence fibers
-- exactly characterize nonvacuous bilateral failure of licensing.
theorem central_oit {C I W : Type} (e : I → C → Prop) (v : I → Prop)
    (j : C → C → Prop) (a b : C → Prop) (g : C → Claim W) (q : Claim W) :
    ((∃ c, Eligible j a b g c) ∧
      Mixed e v (Eligible j a b g) g q) ↔
    ((∃ c, Eligible j a b g c) ∧
      ¬ Licensed e v (Eligible j a b g) g q ∧
      ¬ Licensed e v (Eligible j a b g) g (fun w => ¬ q w)) := by
  constructor
  · rintro ⟨he, hm⟩
    exact ⟨he, (bilateral_exact e v (Eligible j a b g) g q).mpr hm⟩
  · rintro ⟨he, hp, hn⟩
    exact ⟨he, (bilateral_exact e v (Eligible j a b g) g q).mp ⟨hp, hn⟩⟩

-- Any licensed target must exclude every countermodel criterion from
-- the eligible evidence fiber of at least one chosen criterion.
theorem bridge_burden {C I W : Type} (e : I → C → Prop) (v : I → Prop)
    (b : C → Prop) (g : C → Claim W) (q : Claim W)
    (h : Licensed e v b g q) :
    ∃ c, b c ∧ ∀ d w, b d → g d w → ¬ q w → ¬ Agree e v c d := by
  obtain ⟨c, hc, hp⟩ := (licensed_exact e v b g q).mp h
  refine ⟨c, hc, ?_⟩
  intro d w hd hw hn he
  exact hn (hp d hd he w hw)

theorem license_monotone_evidence {C I W : Type} (e : I → C → Prop)
    (v v' : I → Prop) (b : C → Prop) (g : C → Claim W) (q : Claim W)
    (hv : ∀ i, v i → v' i) (h : Licensed e v b g q) :
    Licensed e v' b g q := by
  obtain ⟨c, hc, hp⟩ := (licensed_exact e v b g q).mp h
  exact (licensed_exact e v' b g q).mpr
    ⟨c, hc, fun d hd he => hp d hd (fun i hi => he i (hv i hi))⟩

-- A concrete nonvacuous witness: both criteria have supplied anchors
-- and a model. The target differs, although the evidence is identical.
def All (_ : Bool) : Prop := True
def NoEdge (_ _ : Bool) : Prop := False
def E (_ _ : Bool) : Prop := False
def Base (c w : Bool) : Prop := w = c
def Target (w : Bool) : Prop := w = true
def FineE (i c : Bool) : Prop := i = true ∧ c = true

theorem bool_eligible (c : Bool) : Eligible NoEdge All All Base c :=
  ⟨True.intro, Grounded.anchor c True.intro, ⟨c, rfl⟩⟩

theorem bool_agree (c d : Bool) : Agree E All c d :=
  fun _ _ => Iff.rfl

theorem bool_mixed : Mixed E All (Eligible NoEdge All All Base) Base Target := by
  intro c _
  exact ⟨⟨true, true, bool_eligible true, bool_agree c true, rfl, rfl⟩,
    ⟨false, false, bool_eligible false, bool_agree c false, rfl,
      by change (false : Bool) ≠ true; decide⟩⟩

theorem central_nonvacuous_example :
    (∃ c, Eligible NoEdge All All Base c) ∧
      ¬ Licensed E All (Eligible NoEdge All All Base) Base Target ∧
      ¬ Licensed E All (Eligible NoEdge All All Base) Base (fun w => ¬ Target w) :=
  (central_oit E All NoEdge All All Base Target).mp
    ⟨⟨true, bool_eligible true⟩, bool_mixed⟩

theorem fine_agreement (c d : Bool) (h : Agree FineE All c d) : c = d := by
  have hh := h true True.intro
  cases c <;> cases d
  · rfl
  · exfalso
    have hz : FineE true false := hh.mpr ⟨rfl, rfl⟩
    exact (by decide : (false : Bool) ≠ true) hz.2
  · exfalso
    have hz : FineE true false := hh.mp ⟨rfl, rfl⟩
    exact (by decide : (false : Bool) ≠ true) hz.2
  · rfl

theorem fine_positive :
    Licensed FineE All (Eligible NoEdge All All Base) Base Target := by
  apply (licensed_exact FineE All (Eligible NoEdge All All Base) Base Target).mpr
  refine ⟨true, bool_eligible true, ?_⟩
  intro d _ he w hw
  exact hw.trans (fine_agreement true d he).symm

theorem fine_negative :
    Licensed FineE All (Eligible NoEdge All All Base) Base (fun w => ¬ Target w) := by
  apply (licensed_exact FineE All (Eligible NoEdge All All Base) Base (fun w => ¬ Target w)).mpr
  refine ⟨false, bool_eligible false, ?_⟩
  intro d _ he w hw hq
  change w = d at hw
  change w = true at hq
  have hf : w = false := hw.trans (fine_agreement false d he).symm
  exact (by decide : (false : Bool) ≠ true) (hf.symm.trans hq)

-- Boundary: the same anchor and base package admits both directions
-- under different choices once evidence separates the criteria.
theorem not_universal_skepticism :
    Licensed FineE All (Eligible NoEdge All All Base) Base Target ∧
      Licensed FineE All (Eligible NoEdge All All Base) Base (fun w => ¬ Target w) :=
  ⟨fine_positive, fine_negative⟩

end OIT.CentralMetaTheorem


/-!
Standalone final audit. The preceding central declarations are an
unchanged snapshot of commit 8128b7b. CI compiles standalone sources.
These tests concern formal consequences of the stipulated methodology,
not its universal philosophical validity or the originality of OIT.
-/
namespace OIT.CentralMetaTheorem.FinalAudit

theorem fixed_choice_consistent {C I W : Type} (e : I → C → Prop)
    (v : I → Prop) (b s : C → Prop) (g : C → Claim W)
    (p r : Policy W) (q : Claim W)
    (hc : Choice e v b s) (hl : ∀ c, b c → Sat (g c))
    (hp : Accepts b s g p q)
    (hn : Accepts b s g r (fun w => ¬ q w)) : False := by
  obtain ⟨c, hb, hs⟩ := hc.1
  obtain ⟨w, hw⟩ := hl c hb
  exact hn.2 c hb hs _ hn.1 w hw (hp.2 c hb hs q hp.1 w hw)

theorem mixed_blocks_every_choice {C I W : Type} (e : I → C → Prop)
    (v : I → Prop) (b s : C → Prop) (g : C → Claim W)
    (p : Policy W) (q : Claim W)
    (hm : Mixed e v b g q) (hc : Choice e v b s)
    (hsound : ∀ c, b c → s c → Sound (g c) p) :
    ¬ p q ∧ ¬ p (fun w => ¬ q w) := by
  have h := (bilateral_exact e v b g q).mpr hm
  exact ⟨fun hp => h.1 ⟨s, p, hc, hp, hsound⟩,
    fun hn => h.2 ⟨s, p, hc, hn, hsound⟩⟩

theorem negation_symmetry {C I W : Type} (e : I → C → Prop)
    (v : I → Prop) (b : C → Prop) (g : C → Claim W) (q : Claim W) :
    Mixed e v b g q ↔ Mixed e v b g (fun w => ¬ q w) := by
  classical
  constructor
  · intro h c hc
    obtain ⟨⟨d, w, hd, he, hw, hp⟩, hn⟩ := h c hc
    exact ⟨hn, ⟨d, w, hd, he, hw, fun hq => hq hp⟩⟩
  · intro h c hc
    obtain ⟨hn, ⟨d, w, hd, he, hw, hnn⟩⟩ := h c hc
    exact ⟨⟨d, w, hd, he, hw, Classical.byContradiction hnn⟩, hn⟩

theorem target_equivalence_invariance {C I W : Type} (e : I → C → Prop)
    (v : I → Prop) (b : C → Prop) (g : C → Claim W) (q r : Claim W)
    (he : ∀ w, q w ↔ r w) :
    Licensed e v b g q ↔ Licensed e v b g r := by
  constructor
  · intro h
    obtain ⟨c, hc, hp⟩ := (licensed_exact e v b g q).mp h
    exact (licensed_exact e v b g r).mpr
      ⟨c, hc, fun d hd ha w hw => (he w).mp (hp d hd ha w hw)⟩
  · intro h
    obtain ⟨c, hc, hp⟩ := (licensed_exact e v b g r).mp h
    exact (licensed_exact e v b g q).mpr
      ⟨c, hc, fun d hd ha w hw => (he w).mpr (hp d hd ha w hw)⟩

theorem bridge_exact {C I W : Type} (e : I → C → Prop)
    (v : I → Prop) (b : C → Prop) (g : C → Claim W) (q : Claim W) :
    Licensed e v b g q ↔
      ∃ c, b c ∧ ∀ d w, b d → g d w → ¬ q w → ¬ Agree e v c d := by
  classical
  constructor
  · exact bridge_burden e v b g q
  · rintro ⟨c, hc, h⟩
    apply (licensed_exact e v b g q).mpr
    refine ⟨c, hc, ?_⟩
    intro d hd he w hw
    by_contra hn
    exact h d w hd hw hn he

def NoneB (_ : Bool) : Prop := False

theorem empty_mixed : Mixed E All NoneB Base Target :=
  fun _ h => False.elim h

theorem empty_unlicensed : ¬ Licensed E All NoneB Base Target := by
  intro h
  obtain ⟨c, hc, _⟩ := (licensed_exact E All NoneB Base Target).mp h
  exact hc

theorem empty_not_nonvacuous : ¬ ∃ c, NoneB c := by
  rintro ⟨_, h⟩
  exact h

def Pos (c : Bool) : Prop := c = true
def Neg (c : Bool) : Prop := c = false
def Always : Policy Bool := fun _ => True
def ExactPos : Policy Bool := fun q => Entails (Base true) q

-- Dropping neutral selection permits a target despite mixed evidence.
theorem without_neutrality :
    (∃ c, Eligible NoEdge All All Base c ∧ Pos c) ∧
    Accepts (Eligible NoEdge All All Base) Pos Base ExactPos Target := by
  refine ⟨⟨true, bool_eligible true, rfl⟩, ?_, ?_⟩
  · exact fun _ h => h
  · intro c _ hc q h w hw
    change c = true at hc
    change w = c at hw
    exact h w (hw.trans hc)

theorem pos_not_neutral : ¬ Choice E All (Eligible NoEdge All All Base) Pos := by
  intro h
  have hp := (h.2 true false (bool_eligible true) (bool_eligible false)
    (bool_agree true false)).mp (show Pos true from rfl)
  change (false : Bool) = true at hp
  exact (by decide : (false : Bool) ≠ true) hp

-- Dropping soundness permits both targets under the same neutral choice.
theorem all_choice : Choice E All (Eligible NoEdge All All Base) All :=
  ⟨⟨true, bool_eligible true, True.intro⟩, fun _ _ _ _ _ => Iff.rfl⟩

theorem unsound_both : Always Target ∧ Always (fun w => ¬ Target w) :=
  ⟨True.intro, True.intro⟩

theorem always_not_sound : ¬ Sound (Base false) Always := by
  intro h
  have hp := h Target True.intro false rfl
  change (false : Bool) = true at hp
  exact (by decide : (false : Bool) ≠ true) hp

-- Dropping satisfiability licenses contradictory targets.
def EmptyBase (_ _ : Bool) : Prop := False

theorem empty_base_both :
    Licensed E All All EmptyBase Target ∧
      Licensed E All All EmptyBase (fun w => ¬ Target w) := by
  constructor
  · exact (licensed_exact E All All EmptyBase Target).mpr
      ⟨true, True.intro, fun _ _ _ _ hw => False.elim hw⟩
  · exact (licensed_exact E All All EmptyBase (fun w => ¬ Target w)).mpr
      ⟨true, True.intro, fun _ _ _ _ hw => False.elim hw⟩

-- Restricting admissibility to the target-favoring criterion
-- produces a license even when the supplied evidence is unchanged.
theorem restricted_admission_licenses :
    Licensed E All (Eligible NoEdge All Pos Base) Base Target := by
  apply (licensed_exact E All (Eligible NoEdge All Pos Base) Base Target).mpr
  refine ⟨true, ⟨rfl, Grounded.anchor true True.intro, ⟨true, rfl⟩⟩, ?_⟩
  intro d hd _ w hw
  exact hw.trans hd.1

theorem opposite_restricted_admission_licenses :
    Licensed E All (Eligible NoEdge All Neg Base) Base (fun w => ¬ Target w) := by
  apply (licensed_exact E All (Eligible NoEdge All Neg Base) Base (fun w => ¬ Target w)).mpr
  refine ⟨false, ⟨rfl, Grounded.anchor false True.intro, ⟨false, rfl⟩⟩, ?_⟩
  intro d hd _ w hw hq
  change w = d at hw
  change w = true at hq
  have hf : w = false := hw.trans hd.1
  exact (by decide : (false : Bool) ≠ true) (hf.symm.trans hq)

-- Valid targets remain licensable whenever an eligible criterion exists.
theorem logical_truth_licensed {C I W : Type} (e : I → C → Prop)
    (v : I → Prop) (b : C → Prop) (g : C → Claim W) (q : Claim W)
    (he : ∃ c, b c) (ht : ∀ w, q w) : Licensed e v b g q := by
  obtain ⟨c, hc⟩ := he
  exact (licensed_exact e v b g q).mpr ⟨c, hc, fun _ _ _ w _ => ht w⟩

-- Interpret a unary first-order predicate on a singleton domain.
-- Target is the truth of the sentence ∃ x P(x).
def PredInterpretation (w : Bool) (_ : Unit) : Prop := w = true
def ExistentialSentence (w : Bool) : Prop := ∃ x : Unit, PredInterpretation w x

theorem sentence_truth_exact (w : Bool) : Target w ↔ ExistentialSentence w := by
  constructor
  · intro h
    exact ⟨(), h⟩
  · rintro ⟨_, h⟩
    exact h

theorem first_order_example :
    (∃ c, Eligible NoEdge All All Base c) ∧
      ¬ Licensed E All (Eligible NoEdge All All Base) Base ExistentialSentence ∧
      ¬ Licensed E All (Eligible NoEdge All All Base) Base
        (fun w => ¬ ExistentialSentence w) := by
  obtain ⟨he, hp, hn⟩ := central_nonvacuous_example
  refine ⟨he, ?_, ?_⟩
  · intro h
    exact hp ((target_equivalence_invariance E All (Eligible NoEdge All All Base)
      Base Target ExistentialSentence sentence_truth_exact).mpr h)
  · intro h
    apply hn
    apply (target_equivalence_invariance E All (Eligible NoEdge All All Base) Base
      (fun w => ¬ Target w) (fun w => ¬ ExistentialSentence w) ?_).mpr h
    intro w
    exact ⟨fun hn hs => hn ((sentence_truth_exact w).mpr hs),
      fun hn ht => hn ((sentence_truth_exact w).mp ht)⟩

end OIT.CentralMetaTheorem.FinalAudit

#print axioms OIT.CentralMetaTheorem.FinalAudit.fixed_choice_consistent
#print axioms OIT.CentralMetaTheorem.FinalAudit.mixed_blocks_every_choice
#print axioms OIT.CentralMetaTheorem.FinalAudit.negation_symmetry
#print axioms OIT.CentralMetaTheorem.FinalAudit.target_equivalence_invariance
#print axioms OIT.CentralMetaTheorem.FinalAudit.bridge_exact
#print axioms OIT.CentralMetaTheorem.FinalAudit.empty_mixed
#print axioms OIT.CentralMetaTheorem.FinalAudit.empty_unlicensed
#print axioms OIT.CentralMetaTheorem.FinalAudit.empty_not_nonvacuous
#print axioms OIT.CentralMetaTheorem.FinalAudit.without_neutrality
#print axioms OIT.CentralMetaTheorem.FinalAudit.pos_not_neutral
#print axioms OIT.CentralMetaTheorem.FinalAudit.all_choice
#print axioms OIT.CentralMetaTheorem.FinalAudit.unsound_both
#print axioms OIT.CentralMetaTheorem.FinalAudit.always_not_sound
#print axioms OIT.CentralMetaTheorem.FinalAudit.empty_base_both
#print axioms OIT.CentralMetaTheorem.FinalAudit.restricted_admission_licenses
#print axioms OIT.CentralMetaTheorem.FinalAudit.opposite_restricted_admission_licenses
#print axioms OIT.CentralMetaTheorem.FinalAudit.logical_truth_licensed
#print axioms OIT.CentralMetaTheorem.FinalAudit.sentence_truth_exact
#print axioms OIT.CentralMetaTheorem.FinalAudit.first_order_example
#print axioms OIT.CentralMetaTheorem.central_oit
#eval Lean.versionString
