import Mathlib

/-!
OIT — Meta-Criterion Consolidation.
The justification graph, admissible criteria, criterion-dependent bases,
and deductive acceptance policies are deliberately separate parameters.
The results are conditional, metatheoretic, and do not assert that all
epistemic justification is deductive or well-founded.
-/
namespace OIT.MetaCriterionConsolidation

abbrev Claim (W : Type) := W → Prop
abbrev Policy (W : Type) := Claim W → Prop

def Entails {W : Type} (g q : Claim W) : Prop := ∀ w, g w → q w
def Sound {W : Type} (g : Claim W) (p : Policy W) : Prop :=
  ∀ q, p q → Entails g q
def Complete {W : Type} (g : Claim W) (p : Policy W) : Prop :=
  ∀ q, Entails g q → p q
def Deductive {W : Type} (g : Claim W) : Policy W := fun q => Entails g q
def Open {W : Type} (g q : Claim W) : Prop :=
  (∃ w, g w ∧ q w) ∧ (∃ w, g w ∧ ¬ q w)

def Envelope {C W : Type} (a : C → Prop) (g : C → Claim W) : Claim W :=
  fun w => ∃ c, a c ∧ g c w

def Robust {C W : Type} (a : C → Prop) (g : C → Claim W) (q : Claim W) : Prop :=
  ∀ c, a c → Entails (g c) q

def PossibleAcceptance {C W : Type} (a : C → Prop)
    (g : C → Claim W) (q : Claim W) : Prop :=
  ∃ c, a c ∧ ∃ p : Policy W, Sound (g c) p ∧ p q

def UniformWithhold {C W : Type} (a : C → Prop)
    (g : C → Claim W) (q : Claim W) : Prop :=
  ∀ c, a c → ∀ p : Policy W, Sound (g c) p → ¬ p q

theorem envelope_exact {C W : Type} (a : C → Prop)
    (g : C → Claim W) (q : Claim W) :
    Robust a g q ↔ Entails (Envelope a g) q := by
  constructor
  · intro h w hw
    obtain ⟨c, hc, hg⟩ := hw
    exact h c hc w hg
  · intro h c hc w hw
    exact h w ⟨c, hc, hw⟩

theorem deductive_sound {W : Type} (g : Claim W) : Sound g (Deductive g) :=
  fun _ h => h

theorem deductive_complete {W : Type} (g : Claim W) : Complete g (Deductive g) :=
  fun _ h => h

theorem exact_policy {W : Type} (g : Claim W) (p : Policy W)
    (hs : Sound g p) (hc : Complete g p) :
    ∀ q, p q ↔ Entails g q := fun q => ⟨hs q, hc q⟩

theorem possible_acceptance_exact {C W : Type} (a : C → Prop)
    (g : C → Claim W) (q : Claim W) :
    PossibleAcceptance a g q ↔ ∃ c, a c ∧ Entails (g c) q := by
  constructor
  · rintro ⟨c, hc, p, hs, hp⟩
    exact ⟨c, hc, hs q hp⟩
  · rintro ⟨c, hc, hq⟩
    exact ⟨c, hc, Deductive (g c), deductive_sound (g c), hq⟩

theorem uniform_withhold_exact {C W : Type} (a : C → Prop)
    (g : C → Claim W) (q : Claim W) :
    UniformWithhold a g q ↔ ∀ c, a c → ¬ Entails (g c) q := by
  constructor
  · intro h c hc hq
    exact h c hc (Deductive (g c)) (deductive_sound (g c)) hq
  · intro h c hc p hp hq
    exact h c hc (hp q hq)

theorem robust_acceptance_exact {C W : Type} (a : C → Prop)
    (g : C → Claim W) (q : Claim W) :
    Robust a g q ↔
      ∀ c, a c → ∀ p : Policy W, Sound (g c) p → Complete (g c) p → p q := by
  constructor
  · intro h c hc p _ hp
    exact hp q (h c hc)
  · intro h c hc
    exact h c hc (Deductive (g c)) (deductive_sound (g c)) (deductive_complete (g c))

theorem local_open_withholds {W : Type} (g q : Claim W) (h : Open g q)
    (p : Policy W) (hs : Sound g p) :
    ¬ p q ∧ ¬ p (fun w => ¬ q w) := by
  obtain ⟨⟨x, hx, hqx⟩, ⟨y, hy, hny⟩⟩ := h
  exact ⟨fun hp => hny (hs q hp y hy), fun hp => hs _ hp x hx hqx⟩

theorem local_open_uniform {C W : Type} (a : C → Prop)
    (g : C → Claim W) (q : Claim W) (h : ∀ c, a c → Open (g c) q) :
    UniformWithhold a g q ∧ UniformWithhold a g (fun w => ¬ q w) :=
  ⟨fun c hc p hp => (local_open_withholds (g c) q (h c hc) p hp).1,
   fun c hc p hp => (local_open_withholds (g c) q (h c hc) p hp).2⟩

theorem envelope_open_from_one {C W : Type} (a : C → Prop)
    (g : C → Claim W) (q : Claim W) (c : C) (hc : a c)
    (h : Open (g c) q) : Open (Envelope a g) q := by
  obtain ⟨⟨x, hx, hqx⟩, ⟨y, hy, hny⟩⟩ := h
  exact ⟨⟨x, ⟨c, hc, hx⟩, hqx⟩, ⟨y, ⟨c, hc, hy⟩, hny⟩⟩

theorem envelope_open_blocks_robust {C W : Type} (a : C → Prop)
    (g : C → Claim W) (q : Claim W) (h : Open (Envelope a g) q) :
    ¬ Robust a g q ∧ ¬ Robust a g (fun w => ¬ q w) := by
  have hw := local_open_withholds (Envelope a g) q h
    (Deductive (Envelope a g)) (deductive_sound (Envelope a g))
  exact ⟨fun hq => hw.1 ((envelope_exact a g q).mp hq),
    fun hn => hw.2 ((envelope_exact a g (fun w => ¬ q w)).mp hn)⟩

theorem uniform_bilateral_exact {C W : Type} (a : C → Prop)
    (g : C → Claim W) (q : Claim W) :
    (UniformWithhold a g q ∧ UniformWithhold a g (fun w => ¬ q w)) ↔
      ∀ c, a c → Open (g c) q := by
  classical
  constructor
  · intro h c hc
    have hp := (uniform_withhold_exact a g q).mp h.1 c hc
    have hn := (uniform_withhold_exact a g (fun w => ¬ q w)).mp h.2 c hc
    constructor
    · by_contra he
      apply hn
      exact fun w hw hq => he ⟨w, hw, hq⟩
    · by_contra he
      apply hp
      intro w hw
      by_contra hq
      exact he ⟨w, hw, hq⟩
  · exact local_open_uniform a g q

-- Regression boundary: a predecessor relation alone does not certify
-- that any criterion is epistemically justified.
def ClosedDemand {C : Type} (j : C → C → Prop) (d : C → Prop) : Prop :=
  ∀ c, d c → ∃ k, d k ∧ j k c

def OpenDemand {C : Type} (j : C → C → Prop) (d : C → Prop) : Prop :=
  ∀ c, d c → ∃ k, j k c

inductive ExitPath {C : Type} (j : C → C → Prop) (d : C → Prop) : C → Prop
  | stop (c : C) : ¬ d c → ExitPath j d c
  | step (c k : C) : d c → j k c → ExitPath j d k → ExitPath j d c

theorem closed_no_exit {C : Type} (j : C → C → Prop) (d : C → Prop)
    (h : ClosedDemand j d) (hw : WellFounded j) : ∀ c, ¬ d c := by
  intro c
  apply hw.induction c
  intro x ih hx
  obtain ⟨y, hy, hj⟩ := h x hx
  exact ih y hj hy

theorem wf_open_has_exit_path {C : Type} (j : C → C → Prop) (d : C → Prop)
    (hw : WellFounded j) (ho : OpenDemand j d) (c : C) : ExitPath j d c := by
  classical
  apply hw.induction c
  intro x ih
  by_cases hx : d x
  · obtain ⟨y, hy⟩ := ho x hx
    exact ExitPath.step x y hx hy (ih y hy)
  · exact ExitPath.stop x hx

theorem nonempty_closed_incompatible {C : Type} (j : C → C → Prop)
    (d : C → Prop) (hc : ClosedDemand j d) (he : ∃ c, d c) :
    ¬ WellFounded j := by
  intro hw
  obtain ⟨x, hx⟩ := he
  exact closed_no_exit j d hc hw x hx

-- A finite exit does not imply that every demanded criterion is justified,
-- or even that all predecessor routes terminate. ExitPath is existential.
def AllC : Bool → Prop := fun _ => True
def SplitBase (c w : Bool) : Prop := w = c
def Target (w : Bool) : Prop := w = true

theorem split_envelope_open : Open (Envelope AllC SplitBase) Target :=
  ⟨⟨true, ⟨true, True.intro, rfl⟩, rfl⟩,
   ⟨false, ⟨false, True.intro, rfl⟩, by change (false : Bool) ≠ true; decide⟩⟩

theorem split_positive_possible : PossibleAcceptance AllC SplitBase Target :=
  (possible_acceptance_exact AllC SplitBase Target).mpr
    ⟨true, True.intro, fun _ h => h⟩

theorem split_negative_possible : PossibleAcceptance AllC SplitBase (fun w => ¬ Target w) := by
  apply (possible_acceptance_exact AllC SplitBase (fun w => ¬ Target w)).mpr
  refine ⟨false, True.intro, ?_⟩
  intro w hw hq
  change w = false at hw
  change w = true at hq
  exact (by decide : (false : Bool) ≠ true) (hw.symm.trans hq)

theorem envelope_not_local_withholding :
    Open (Envelope AllC SplitBase) Target ∧
      ¬ UniformWithhold AllC SplitBase Target ∧
      ¬ UniformWithhold AllC SplitBase (fun w => ¬ Target w) := by
  refine ⟨split_envelope_open, ?_, ?_⟩
  · intro h
    obtain ⟨c, hc, p, hp, hq⟩ := split_positive_possible
    exact h c hc p hp hq
  · intro h
    obtain ⟨c, hc, p, hp, hq⟩ := split_negative_possible
    exact h c hc p hp hq

def FlatBase (_ : Bool) (w : Bool) : Prop := w = true
def Cycle (x y : Bool) : Prop := x ≠ y

theorem cycle_closed : ClosedDemand Cycle AllC := by
  intro x _
  cases x
  · exact ⟨true, True.intro, by change (true : Bool) ≠ false; decide⟩
  · exact ⟨false, True.intro, by change (false : Bool) ≠ true; decide⟩

theorem robust_without_wellfoundedness :
    Robust AllC FlatBase Target ∧ ¬ WellFounded Cycle :=
  ⟨fun _ _ _ h => h, nonempty_closed_incompatible Cycle AllC cycle_closed ⟨true, True.intro⟩⟩

theorem robust_without_unique_criterion :
    Robust AllC FlatBase Target ∧ ∃ c d, AllC c ∧ AllC d ∧ c ≠ d :=
  ⟨fun _ _ _ h => h, ⟨true, false, True.intro, True.intro, by decide⟩⟩

-- A well-founded graph does not force the criterion-dependent outcomes
-- to agree. The graph can have no edges and no justification demand.
def NoEdge (_ _ : Bool) : Prop := False

theorem no_edge_wf : WellFounded NoEdge := by
  constructor
  intro x
  apply Acc.intro
  intro y hy
  exact False.elim hy

theorem wellfounded_without_robustness :
    WellFounded NoEdge ∧ ¬ Robust AllC SplitBase Target ∧
      ¬ Robust AllC SplitBase (fun w => ¬ Target w) :=
  ⟨no_edge_wf, envelope_open_blocks_robust AllC SplitBase Target split_envelope_open⟩

end OIT.MetaCriterionConsolidation

#print axioms OIT.MetaCriterionConsolidation.envelope_exact
#print axioms OIT.MetaCriterionConsolidation.deductive_sound
#print axioms OIT.MetaCriterionConsolidation.deductive_complete
#print axioms OIT.MetaCriterionConsolidation.exact_policy
#print axioms OIT.MetaCriterionConsolidation.possible_acceptance_exact
#print axioms OIT.MetaCriterionConsolidation.uniform_withhold_exact
#print axioms OIT.MetaCriterionConsolidation.robust_acceptance_exact
#print axioms OIT.MetaCriterionConsolidation.local_open_withholds
#print axioms OIT.MetaCriterionConsolidation.local_open_uniform
#print axioms OIT.MetaCriterionConsolidation.envelope_open_from_one
#print axioms OIT.MetaCriterionConsolidation.envelope_open_blocks_robust
#print axioms OIT.MetaCriterionConsolidation.uniform_bilateral_exact
#print axioms OIT.MetaCriterionConsolidation.closed_no_exit
#print axioms OIT.MetaCriterionConsolidation.wf_open_has_exit_path
#print axioms OIT.MetaCriterionConsolidation.nonempty_closed_incompatible
#print axioms OIT.MetaCriterionConsolidation.split_envelope_open
#print axioms OIT.MetaCriterionConsolidation.split_positive_possible
#print axioms OIT.MetaCriterionConsolidation.split_negative_possible
#print axioms OIT.MetaCriterionConsolidation.envelope_not_local_withholding
#print axioms OIT.MetaCriterionConsolidation.cycle_closed
#print axioms OIT.MetaCriterionConsolidation.robust_without_wellfoundedness
#print axioms OIT.MetaCriterionConsolidation.robust_without_unique_criterion
#print axioms OIT.MetaCriterionConsolidation.no_edge_wf
#print axioms OIT.MetaCriterionConsolidation.wellfounded_without_robustness
#eval Lean.versionString
