import Mathlib

/-! Standalone integration certificate. Frozen source blob IDs:
OIT_Baseline_Sensitivity_Candidate.lean: 6ec4c387bceddde763bc3a757b5c694fe9ff8dea
OIT_Target_Sensitivity_Audit_Candidate.lean: 65e6140d3271c90df26234123c90480a4cc527e5
Only import and diagnostic commands removed from these source snapshots. -/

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
Unified specification, phase I. Standalone snapshot of the checked
central core above, with an explicit baseline record. Admissibility
is a declared input; finite anchoring is one instance, not mandatory.
The types of criteria, observations and worlds are metatheoretic.
Worlds may be first-order structures with a fixed target translation.
This is a semantic specification, not a general decision procedure.
-/
namespace OIT.UnifiedFramework

open OIT.CentralMetaTheorem (Agree Eligible Licensed Mixed licensed_exact)

structure Baseline (C I W : Type) where
  admit : C → Prop
  evidence : I → C → Prop
  active : I → Prop
  models : C → W → Prop
  live : ∀ c, admit c → ∃ w, models c w

variable {C I W : Type}

def Cell (b : Baseline C I W) (c : C) (w : W) : Prop :=
  ∃ d, b.admit d ∧ Agree b.evidence b.active c d ∧ b.models d w

def Positive (b : Baseline C I W) (c : C) (q : W → Prop) : Prop :=
  b.admit c ∧ ∀ w, Cell b c w → q w

def Open (b : Baseline C I W) (c : C) (q : W → Prop) : Prop :=
  b.admit c ∧ (∃ w, Cell b c w ∧ q w) ∧
    (∃ w, Cell b c w ∧ ¬ q w)

def Possible (b : Baseline C I W) (q : W → Prop) : Prop :=
  ∃ c, Positive b c q

def Robust (b : Baseline C I W) (q : W → Prop) : Prop :=
  (∃ c, b.admit c) ∧ ∀ c, b.admit c → Positive b c q

def Envelope (b : Baseline C I W) (w : W) : Prop :=
  ∃ c, b.admit c ∧ b.models c w

-- Existing finite-anchor specification is an instance.
def anchored (j : C → C → Prop) (a r : C → Prop)
    (e : I → C → Prop) (v : I → Prop) (g : C → W → Prop) :
    Baseline C I W where
  admit := Eligible j a r g
  evidence := e
  active := v
  models := g
  live := fun _ hc => hc.2.2

theorem own_model_in_cell (b : Baseline C I W) (c : C) (w : W)
    (hc : b.admit c) (hw : b.models c w) : Cell b c w :=
  ⟨c, hc, fun _ _ => Iff.rfl, hw⟩

theorem cell_live (b : Baseline C I W) (c : C) (hc : b.admit c) :
    ∃ w, Cell b c w := by
  obtain ⟨w, hw⟩ := b.live c hc
  exact ⟨w, own_model_in_cell b c w hc hw⟩

theorem cell_equivalent (b : Baseline C I W) (c d : C)
    (he : Agree b.evidence b.active c d) (w : W) :
    Cell b c w ↔ Cell b d w := by
  constructor
  · rintro ⟨x, hx, hcx, hw⟩
    exact ⟨x, hx, fun i hi => (he i hi).symm.trans (hcx i hi), hw⟩
  · rintro ⟨x, hx, hdx, hw⟩
    exact ⟨x, hx, fun i hi => (he i hi).trans (hdx i hi), hw⟩

theorem possible_central_exact (b : Baseline C I W) (q : W → Prop) :
    Possible b q ↔ Licensed b.evidence b.active b.admit b.models q := by
  rw [licensed_exact]
  constructor
  · rintro ⟨c, hc, hp⟩
    exact ⟨c, hc, fun d hd he w hw => hp w ⟨d, hd, he, hw⟩⟩
  · rintro ⟨c, hc, hp⟩
    exact ⟨c, hc, fun w ⟨d, hd, he, hw⟩ => hp d hd he w hw⟩

theorem open_central_exact (b : Baseline C I W) (q : W → Prop) :
    (∀ c, b.admit c → Open b c q) ↔
      Mixed b.evidence b.active b.admit b.models q := by
  constructor
  · intro h c hc
    obtain ⟨_, ⟨x, ⟨d, hd, he, hx⟩, hp⟩, ⟨y, ⟨k, hk, hf, hy⟩, hn⟩⟩ := h c hc
    exact ⟨⟨d, x, hd, he, hx, hp⟩, ⟨k, y, hk, hf, hy, hn⟩⟩
  · intro h c hc
    obtain ⟨⟨d, x, hd, he, hx, hp⟩, ⟨k, y, hk, hf, hy, hn⟩⟩ := h c hc
    exact ⟨hc, ⟨x, ⟨d, hd, he, hx⟩, hp⟩, ⟨y, ⟨k, hk, hf, hy⟩, hn⟩⟩

theorem bilateral_exact (b : Baseline C I W) (q : W → Prop) :
    (¬ Possible b q ∧ ¬ Possible b (fun w => ¬ q w)) ↔
      ∀ c, b.admit c → Open b c q := by
  rw [possible_central_exact, possible_central_exact, open_central_exact]
  exact OIT.CentralMetaTheorem.bilateral_exact b.evidence b.active b.admit b.models q

theorem local_exclusive (b : Baseline C I W) (c : C) (q : W → Prop)
    (hp : Positive b c q) (hn : Positive b c (fun w => ¬ q w)) : False := by
  obtain ⟨w, hw⟩ := cell_live b c hp.1
  exact hn.2 w hw (hp.2 w hw)

theorem open_blocks_positive (b : Baseline C I W) (c : C) (q : W → Prop)
    (ho : Open b c q) : ¬ Positive b c q := by
  intro hp
  obtain ⟨w, hw, hn⟩ := ho.2.2
  exact hn (hp.2 w hw)

theorem open_blocks_negative (b : Baseline C I W) (c : C) (q : W → Prop)
    (ho : Open b c q) : ¬ Positive b c (fun w => ¬ q w) := by
  intro hn
  obtain ⟨w, hw, hp⟩ := ho.2.1
  exact hn.2 w hw hp

theorem local_trichotomy (b : Baseline C I W) (c : C) (q : W → Prop)
    (hc : b.admit c) :
    Positive b c q ∨ Positive b c (fun w => ¬ q w) ∨ Open b c q := by
  classical
  by_cases hp : ∀ w, Cell b c w → q w
  · exact Or.inl ⟨hc, hp⟩
  · by_cases hn : ∀ w, Cell b c w → ¬ q w
    · exact Or.inr (Or.inl ⟨hc, hn⟩)
    · refine Or.inr (Or.inr ⟨hc, ?_, ?_⟩)
      · by_contra he
        apply hn
        intro w hw hq
        exact he ⟨w, hw, hq⟩
      · by_contra he
        apply hp
        intro w hw
        by_contra hq
        exact he ⟨w, hw, hq⟩

theorem robust_envelope_exact (b : Baseline C I W) (q : W → Prop) :
    Robust b q ↔ (∃ c, b.admit c) ∧ ∀ w, Envelope b w → q w := by
  constructor
  · rintro ⟨hl, h⟩
    refine ⟨hl, ?_⟩
    rintro w ⟨c, hc, hw⟩
    exact (h c hc).2 w (own_model_in_cell b c w hc hw)
  · rintro ⟨hl, h⟩
    refine ⟨hl, fun c hc => ⟨hc, ?_⟩⟩
    rintro w ⟨d, hd, _, hw⟩
    exact h w ⟨d, hd, hw⟩

theorem robust_implies_possible (b : Baseline C I W) (q : W → Prop)
    (h : Robust b q) : Possible b q := by
  obtain ⟨c, hc⟩ := h.1
  exact ⟨c, h.2 c hc⟩

-- Intra-criterion and inter-criterion witnesses are distinguished.
def Intra (b : Baseline C I W) (c : C) (q : W → Prop) : Prop :=
  (∃ w, b.models c w ∧ q w) ∧ (∃ w, b.models c w ∧ ¬ q w)

def Inter (b : Baseline C I W) (c : C) (q : W → Prop) : Prop :=
  ∃ d k, b.admit d ∧ b.admit k ∧
    Agree b.evidence b.active c d ∧ Agree b.evidence b.active c k ∧
    (∀ w, b.models d w → q w) ∧ (∀ w, b.models k w → ¬ q w)

theorem intra_implies_open (b : Baseline C I W) (c : C) (q : W → Prop)
    (hc : b.admit c) (h : Intra b c q) : Open b c q := by
  obtain ⟨⟨x, hx, hp⟩, ⟨y, hy, hn⟩⟩ := h
  exact ⟨hc, ⟨x, own_model_in_cell b c x hc hx, hp⟩,
    ⟨y, own_model_in_cell b c y hc hy, hn⟩⟩

theorem inter_implies_open (b : Baseline C I W) (c : C) (q : W → Prop)
    (hc : b.admit c) (h : Inter b c q) : Open b c q := by
  obtain ⟨d, k, hd, hk, he, hf, hp, hn⟩ := h
  obtain ⟨x, hx⟩ := b.live d hd
  obtain ⟨y, hy⟩ := b.live k hk
  exact ⟨hc, ⟨x, ⟨d, hd, he, hx⟩, hp x hx⟩, ⟨y, ⟨k, hk, hf, hy⟩, hn y hy⟩⟩

theorem open_decomposition (b : Baseline C I W) (c : C) (q : W → Prop)
    (hc : b.admit c) :
    Open b c q ↔
      (∃ d, b.admit d ∧ Agree b.evidence b.active c d ∧ Intra b d q) ∨
      Inter b c q := by
  classical
  constructor
  · intro ho
    by_cases hi : ∃ d, b.admit d ∧ Agree b.evidence b.active c d ∧ Intra b d q
    · exact Or.inl hi
    · obtain ⟨_, ⟨x, ⟨d, hd, he, hx⟩, hp⟩, ⟨y, ⟨k, hk, hf, hy⟩, hn⟩⟩ := ho
      refine Or.inr ⟨d, k, hd, hk, he, hf, ?_, ?_⟩
      · intro w hw
        by_contra hq
        exact hi ⟨d, hd, he, ⟨⟨x, hx, hp⟩, ⟨w, hw, hq⟩⟩⟩
      · intro w hw hq
        exact hi ⟨k, hk, hf, ⟨⟨w, hw, hq⟩, ⟨y, hy, hn⟩⟩⟩
  · rintro (⟨d, hd, he, ⟨⟨x, hx, hp⟩, ⟨y, hy, hn⟩⟩⟩ | hi)
    · exact ⟨hc, ⟨x, ⟨d, hd, he, hx⟩, hp⟩, ⟨y, ⟨d, hd, he, hy⟩, hn⟩⟩
    · exact inter_implies_open b c q hc hi

-- Operations are distinguished by their hypotheses, although they
-- share the semantic inclusion principle.
theorem partition_refinement (b f : Baseline C I W)
    (ha : ∀ d, f.admit d → b.admit d)
    (hg : ∀ d w, f.models d w → b.models d w)
    (he : ∀ c d, Agree f.evidence f.active c d →
      Agree b.evidence b.active c d) :
    ∀ c w, Cell f c w → Cell b c w := by
  rintro c w ⟨d, hd, hf, hw⟩
  exact ⟨d, ha d hd, he c d hf, hg d w hw⟩

theorem positive_transfer (b f : Baseline C I W) (c : C) (q : W → Prop)
    (hc : f.admit c) (hs : ∀ w, Cell f c w → Cell b c w)
    (hp : Positive b c q) : Positive f c q :=
  ⟨hc, fun w hw => hp.2 w (hs w hw)⟩

-- Same eligible criteria and model classes: partition choice does
-- not change global robust consequence, unlike existential licensing.
theorem robust_partition_invariant (b f : Baseline C I W) (q : W → Prop)
    (ha : ∀ d, b.admit d ↔ f.admit d)
    (hg : ∀ d w, b.models d w ↔ f.models d w) :
    Robust b q ↔ Robust f q := by
  rw [robust_envelope_exact, robust_envelope_exact]
  constructor
  · rintro ⟨⟨c, hc⟩, h⟩
    refine ⟨⟨c, (ha c).mp hc⟩, ?_⟩
    rintro w ⟨d, hd, hw⟩
    exact h w ⟨d, (ha d).mpr hd, (hg d w).mpr hw⟩
  · rintro ⟨⟨c, hc⟩, h⟩
    refine ⟨⟨c, (ha c).mpr hc⟩, ?_⟩
    rintro w ⟨d, hd, hw⟩
    exact h w ⟨d, (ha d).mp hd, (hg d w).mp hw⟩

-- A family profile is not a single Boolean aggregate. A robust
-- aggregate is separately defined and excludes an empty family.
def FamilyRobust {J : Type} (f : J → Baseline C I W)
    (admissible : J → Prop) (q : W → Prop) : Prop :=
  (∃ j, admissible j) ∧ ∀ j, admissible j → Robust (f j) q

theorem empty_family_abstains {J : Type} (f : J → Baseline C I W)
    (a : J → Prop) (q : W → Prop) (h : ∀ j, ¬ a j) :
    ¬ FamilyRobust f a q := by
  rintro ⟨⟨j, hj⟩, _⟩
  exact h j hj

theorem family_not_both {J : Type} (f : J → Baseline C I W)
    (a : J → Prop) (q : W → Prop)
    (hp : FamilyRobust f a q) (hn : FamilyRobust f a (fun w => ¬ q w)) : False := by
  obtain ⟨j, hj⟩ := hp.1
  obtain ⟨c, hc⟩ := (hp.2 j hj).1
  exact local_exclusive (f j) c q ((hp.2 j hj).2 c hc) ((hn.2 j hj).2 c hc)

theorem family_restriction {J : Type} (f : J → Baseline C I W)
    (a r : J → Prop) (q : W → Prop)
    (hl : ∃ j, r j) (hs : ∀ j, r j → a j)
    (h : FamilyRobust f a q) : FamilyRobust f r q :=
  ⟨hl, fun j hj => h.2 j (hs j hj)⟩

end OIT.UnifiedFramework


/-!
Unified framework, phase II: finite bridge sensitivity.
A bridge library is a declared input. Restrictions are applied to a
fixed eligible evidence cell; this is not a partition refinement.
Support includes satisfiability. Minimal means inclusion-minimal,
not minimum cardinality, and not independent epistemic warrant.
All results are semantic specifications, not a decision procedure
for arbitrary first-order entailment.
-/
namespace OIT.BaselineSensitivity

open OIT.UnifiedFramework (Baseline Cell cell_live)

variable {C I W A : Type}

def Restricted (b : Baseline C I W) (c : C) (bridge : A → W → Prop)
    (s : Finset A) (w : W) : Prop :=
  Cell b c w ∧ ∀ a ∈ s, bridge a w

def Support (b : Baseline C I W) (c : C) (bridge : A → W → Prop)
    (s : Finset A) (q : W → Prop) : Prop :=
  b.admit c ∧ (∃ w, Restricted b c bridge s w) ∧
    ∀ w, Restricted b c bridge s w → q w

def Minimal (b : Baseline C I W) (c : C) (bridge : A → W → Prop)
    (s : Finset A) (q : W → Prop) : Prop :=
  Support b c bridge s q ∧
    ∀ t : Finset A, t ⊂ s → ¬ Support b c bridge t q

theorem restricted_antitone (b : Baseline C I W) (c : C)
    (bridge : A → W → Prop) (s t : Finset A)
    (hst : s ⊆ t) (w : W) (hw : Restricted b c bridge t w) :
    Restricted b c bridge s w :=
  ⟨hw.1, fun a ha => hw.2 a (hst ha)⟩

theorem empty_restriction (b : Baseline C I W) (c : C)
    (bridge : A → W → Prop) (w : W) :
    Restricted b c bridge ∅ w ↔ Cell b c w := by
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    simp

theorem empty_support_exact (b : Baseline C I W) (c : C)
    (bridge : A → W → Prop) (q : W → Prop) :
    Support b c bridge ∅ q ↔ OIT.UnifiedFramework.Positive b c q := by
  constructor
  · rintro ⟨hc, _, h⟩
    exact ⟨hc, fun w hw => h w ((empty_restriction b c bridge w).mpr hw)⟩
  · rintro ⟨hc, h⟩
    obtain ⟨w, hw⟩ := cell_live b c hc
    exact ⟨hc, ⟨w, (empty_restriction b c bridge w).mpr hw⟩,
      fun x hx => h x hx.1⟩

theorem support_transfer_if_live (b : Baseline C I W) (c : C)
    (bridge : A → W → Prop) (s t : Finset A) (q : W → Prop)
    (hst : s ⊆ t) (hl : ∃ w, Restricted b c bridge t w)
    (hs : Support b c bridge s q) : Support b c bridge t q :=
  ⟨hs.1, hl, fun w hw => hs.2.2 w (restricted_antitone b c bridge s t hst w hw)⟩

theorem inconsistent_not_support (b : Baseline C I W) (c : C)
    (bridge : A → W → Prop) (s : Finset A) (q : W → Prop)
    (h : ¬ ∃ w, Restricted b c bridge s w) : ¬ Support b c bridge s q :=
  fun hs => h hs.2.1

theorem opposite_support_exclusive (b : Baseline C I W) (c : C)
    (bridge : A → W → Prop) (s : Finset A) (q : W → Prop)
    (hp : Support b c bridge s q)
    (hn : Support b c bridge s (fun w => ¬ q w)) : False := by
  obtain ⟨w, hw⟩ := hp.2.1
  exact hn.2.2 w hw (hp.2.2 w hw)

-- Generic finite minimization. No decidability hypothesis on P.
theorem finite_minimal {X : Type} (p : Finset X → Prop)
    (pool : Finset X) (h : p pool) :
    ∃ s : Finset X, s ⊆ pool ∧ p s ∧
      ∀ t : Finset X, t ⊂ s → ¬ p t := by
  classical
  have hex : ∃ n : ℕ, ∃ s : Finset X, s ⊆ pool ∧ p s ∧ s.card = n :=
    ⟨pool.card, pool, fun _ ha => ha, h, rfl⟩
  obtain ⟨s, hs, hp, hc⟩ := Nat.find_spec hex
  refine ⟨s, hs, hp, ?_⟩
  intro t ht hpt
  have hle : Nat.find hex ≤ t.card :=
    Nat.find_min' hex ⟨t, fun a ha => hs (ht.subset ha), hpt, rfl⟩
  have hlt := Finset.card_lt_card ht
  rw [hc] at hlt
  exact (Nat.not_lt_of_ge hle) hlt

theorem minimal_exists (b : Baseline C I W) (c : C)
    (bridge : A → W → Prop) (pool : Finset A) (q : W → Prop)
    (hp : Support b c bridge pool q) :
    ∃ s : Finset A, s ⊆ pool ∧ Minimal b c bridge s q := by
  obtain ⟨s, hs, h, hm⟩ := finite_minimal
    (fun t => Support b c bridge t q) pool hp
  exact ⟨s, hs, h, hm⟩

-- Minimality has an explicit countermodel certificate for every
-- proper subset: the original supporting witness ensures liveness.
theorem minimal_countermodels (b : Baseline C I W) (c : C)
    (bridge : A → W → Prop) (s : Finset A) (q : W → Prop) :
    Minimal b c bridge s q ↔
      Support b c bridge s q ∧
      ∀ t : Finset A, t ⊂ s →
        ∃ w, Restricted b c bridge t w ∧ ¬ q w := by
  classical
  constructor
  · rintro ⟨hs, hm⟩
    refine ⟨hs, ?_⟩
    intro t ht
    obtain ⟨w, hw⟩ := hs.2.1
    by_contra hno
    apply hm t ht
    refine ⟨hs.1, ⟨w, restricted_antitone b c bridge t s ht.subset w hw⟩, ?_⟩
    intro x hx
    by_contra hn
    exact hno ⟨x, hx, hn⟩
  · rintro ⟨hs, hm⟩
    refine ⟨hs, ?_⟩
    intro t ht h
    obtain ⟨w, hw, hn⟩ := hm t ht
    exact hn (h.2.2 w hw)

def FamilySupport {J : Type} (f : J → Baseline C I W)
    (active : J → Prop) (center : J → C) (bridge : A → W → Prop)
    (s : Finset A) (q : W → Prop) : Prop :=
  (∃ j, active j) ∧ ∀ j, active j → Support (f j) (center j) bridge s q

def FamilyMinimal {J : Type} (f : J → Baseline C I W)
    (active : J → Prop) (center : J → C) (bridge : A → W → Prop)
    (s : Finset A) (q : W → Prop) : Prop :=
  FamilySupport f active center bridge s q ∧
  ∀ t : Finset A, t ⊂ s → ¬ FamilySupport f active center bridge t q

theorem family_minimal_exists {J : Type} (f : J → Baseline C I W)
    (active : J → Prop) (center : J → C) (bridge : A → W → Prop)
    (pool : Finset A) (q : W → Prop)
    (hp : FamilySupport f active center bridge pool q) :
    ∃ s : Finset A, s ⊆ pool ∧ FamilyMinimal f active center bridge s q := by
  obtain ⟨s, hs, h, hm⟩ := finite_minimal
    (fun t => FamilySupport f active center bridge t q) pool hp
  exact ⟨s, hs, h, hm⟩

theorem family_support_restriction {J : Type} (f : J → Baseline C I W)
    (a r : J → Prop) (center : J → C) (bridge : A → W → Prop)
    (s : Finset A) (q : W → Prop) (hl : ∃ j, r j)
    (hr : ∀ j, r j → a j) (hp : FamilySupport f a center bridge s q) :
    FamilySupport f r center bridge s q :=
  ⟨hl, fun j hj => hp.2 j (hr j hj)⟩

theorem family_minimal_countermodels {J : Type} (f : J → Baseline C I W)
    (active : J → Prop) (center : J → C) (bridge : A → W → Prop)
    (s : Finset A) (q : W → Prop) :
    FamilyMinimal f active center bridge s q ↔
      FamilySupport f active center bridge s q ∧
      ∀ t : Finset A, t ⊂ s →
        ∃ j w, active j ∧ Restricted (f j) (center j) bridge t w ∧ ¬ q w := by
  classical
  constructor
  · rintro ⟨hs, hm⟩
    refine ⟨hs, ?_⟩
    intro t ht
    by_contra hno
    apply hm t ht
    refine ⟨hs.1, ?_⟩
    intro j hj
    have h := hs.2 j hj
    obtain ⟨w, hw⟩ := h.2.1
    refine ⟨h.1, ⟨w, restricted_antitone (f j) (center j) bridge t s ht.subset w hw⟩, ?_⟩
    intro x hx
    by_contra hn
    exact hno ⟨j, x, hj, hx, hn⟩
  · rintro ⟨hs, hm⟩
    refine ⟨hs, ?_⟩
    intro t ht h
    obtain ⟨j, w, hj, hw, hn⟩ := hm t ht
    exact hn ((h.2 j hj).2.2 w hw)

-- Example: two independent Boolean constraints jointly force the
-- target, neither alone does. This is illustrative, not historical.
def toy (k : Bool) : Baseline Unit Unit (Bool × Bool) where
  admit := fun _ => True
  evidence := fun _ _ => True
  active := fun _ => True
  models := fun _ w => k = false ∨ w.1 = true
  live := by
    intro _ _
    exact ⟨(true, true), Or.inr rfl⟩

def toyBridge (a : Bool) (w : Bool × Bool) : Prop :=
  if a then w.1 = true else w.2 = true

def toyTarget (w : Bool × Bool) : Prop :=
  w.1 = true ∧ w.2 = true

def both : Finset Bool := {true, false}

theorem toy_cell (k : Bool) (w : Bool × Bool) :
    Cell (toy k) () w ↔ k = false ∨ w.1 = true := by
  constructor
  · rintro ⟨_, _, _, hw⟩
    exact hw
  · intro hw
    exact ⟨(), True.intro, fun _ _ => Iff.rfl, hw⟩

theorem toy_joint_support (k : Bool) :
    Support (toy k) () toyBridge both toyTarget := by
  refine ⟨True.intro, ⟨(true, true), (toy_cell k _).mpr (Or.inr rfl), ?_⟩, ?_⟩
  · intro a _
    cases a <;> rfl
  · intro w hw
    have h1 := hw.2 true (by decide)
    have h2 := hw.2 false (by decide)
    exact ⟨h1, h2⟩

theorem toy_first_not_enough :
    ¬ Support (toy false) () toyBridge {true} toyTarget := by
  intro h
  have hw : Restricted (toy false) () toyBridge {true} (true, false) := by
    refine ⟨(toy_cell false _).mpr (Or.inl rfl), ?_⟩
    intro a ha
    have he : a = true := Finset.mem_singleton.mp ha
    subst a
    rfl
  have hh := (h.2.2 _ hw).2
  exact (by decide : (false : Bool) ≠ true) hh

theorem toy_second_not_enough :
    ¬ Support (toy false) () toyBridge {false} toyTarget := by
  intro h
  have hw : Restricted (toy false) () toyBridge {false} (false, true) := by
    refine ⟨(toy_cell false _).mpr (Or.inl rfl), ?_⟩
    intro a ha
    have he : a = false := Finset.mem_singleton.mp ha
    subst a
    rfl
  have hh := (h.2.2 _ hw).1
  exact (by decide : (false : Bool) ≠ true) hh

theorem toy_second_enough_on_stronger :
    Support (toy true) () toyBridge {false} toyTarget := by
  refine ⟨True.intro, ⟨(true, true), (toy_cell true _).mpr (Or.inr rfl), ?_⟩, ?_⟩
  · intro a ha
    have he : a = false := Finset.mem_singleton.mp ha
    subst a
    rfl
  · intro w hw
    refine ⟨?_, hw.2 false (by decide)⟩
    rcases (toy_cell true w).mp hw.1 with h | h
    · exact False.elim ((by decide : (true : Bool) ≠ false) h)
    · exact h

end OIT.BaselineSensitivity





/-! OIT cycle VI-1: target sensitivity on a fixed semantic base.
W is a type of interpretations. Claim predicates belong to the
metatheory, not the object language; for a FOL application instantiate
them with satisfaction of sentences. Countermodel existence is relative
to W; completeness for arbitrary FOL or finite models is not claimed.
This is a semantic certificate calculus, not a decision algorithm.
No claim of mathematical novelty for standard consequence laws. -/
namespace OIT.TargetSensitivity

abbrev Claim (W : Type) := W → Prop
variable {W : Type}

def Entails (g p : Claim W) : Prop := ∀ w, g w → p w
def Sat (g : Claim W) : Prop := ∃ w, g w
def Pos (g p : Claim W) : Prop := Entails g p
def Neg (g p : Claim W) : Prop := Entails g (fun w => ¬ p w)
def Open (g p : Claim W) : Prop :=
  (∃ w, g w ∧ p w) ∧ (∃ w, g w ∧ ¬ p w)

-- Orientation: p is weaker than q relative to g.
def Weaker (g p q : Claim W) : Prop := ∀ w, g w → q w → p w
def Gap (g p q : Claim W) : Prop := ∃ w, g w ∧ p w ∧ ¬ q w

theorem positive_transfer (g p q : Claim W) (h : Weaker g p q) :
    Pos g q → Pos g p :=
  fun hq w hw => h w hw (hq w hw)

theorem negative_transfer (g p q : Claim W) (h : Weaker g p q) :
    Neg g p → Neg g q :=
  fun hp w hw hq => hp w hw (h w hw hq)

theorem trichotomy (g p : Claim W) :
    Pos g p ∨ Open g p ∨ Neg g p := by
  classical
  by_cases hp : Pos g p
  · exact Or.inl hp
  · by_cases hn : Neg g p
    · exact Or.inr (Or.inr hn)
    · right
      left
      constructor
      · by_contra h
        apply hn
        intro w hw hq
        exact h ⟨w, hw, hq⟩
      · by_contra h
        apply hp
        intro w hw
        by_contra hq
        exact h ⟨w, hw, hq⟩

theorem positive_negative_exclusive (g p : Claim W) (hs : Sat g) :
    ¬ (Pos g p ∧ Neg g p) := by
  rintro ⟨hp, hn⟩
  obtain ⟨w, hw⟩ := hs
  exact hn w hw (hp w hw)

theorem open_exclusive (g p : Claim W) :
    Open g p → ¬ Pos g p ∧ ¬ Neg g p := by
  rintro ⟨⟨u, hu, hpu⟩, ⟨v, hv, hpv⟩⟩
  exact ⟨fun hp => hpv (hp v hv), fun hn => hn u hu hpu⟩

theorem six_transitions (g p q : Claim W) (h : Weaker g p q) :
    (Pos g p ∧ Pos g q) ∨
    (Pos g p ∧ Open g q) ∨
    (Pos g p ∧ Neg g q) ∨
    (Open g p ∧ Open g q) ∨
    (Open g p ∧ Neg g q) ∨
    (Neg g p ∧ Neg g q) := by
  rcases trichotomy g p with hp | hp | hp
  · rcases trichotomy g q with hq | hq | hq
    · exact Or.inl ⟨hp, hq⟩
    · exact Or.inr (Or.inl ⟨hp, hq⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hp, hq⟩))
  · rcases trichotomy g q with hq | hq | hq
    · exact False.elim ((open_exclusive g p hp).1 (positive_transfer g p q h hq))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hq⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, hq⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hp, negative_transfer g p q h hp⟩))))

-- Exact decomposition of a countermodel to the stronger target.
theorem negative_witness_split (g p q : Claim W) (h : Weaker g p q) :
    (∃ w, g w ∧ ¬ q w) ↔
      (∃ w, g w ∧ ¬ p w) ∨ Gap g p q := by
  classical
  constructor
  · rintro ⟨w, hw, hn⟩
    by_cases hp : p w
    · exact Or.inr ⟨w, hw, hp, hn⟩
    · exact Or.inl ⟨w, hw, hp⟩
  · rintro (⟨w, hw, hn⟩ | ⟨w, hw, _, hn⟩)
    · exact ⟨w, hw, fun hq => hn (h w hw hq)⟩
    · exact ⟨w, hw, hn⟩

theorem positive_witness_split (g p q : Claim W) (h : Weaker g p q) :
    (∃ w, g w ∧ p w) ↔
      (∃ w, g w ∧ q w) ∨ Gap g p q := by
  classical
  constructor
  · rintro ⟨w, hw, hp⟩
    by_cases hq : q w
    · exact Or.inl ⟨w, hw, hq⟩
    · exact Or.inr ⟨w, hw, hp, hq⟩
  · rintro (⟨w, hw, hq⟩ | ⟨w, hw, hp, _⟩)
    · exact ⟨w, hw, h w hw hq⟩
    · exact ⟨w, hw, hp⟩

theorem positive_loss_exact (g p q : Claim W) (hp : Pos g p) :
    ¬ Pos g q ↔ Gap g p q := by
  classical
  constructor
  · intro hn
    by_contra hg
    apply hn
    intro w hw
    by_contra hq
    exact hg ⟨w, hw, hp w hw, hq⟩
  · rintro ⟨w, hw, _, hn⟩ hq
    exact hn (hq w hw)

-- Comparison of two live reconstructions in the same base.
def Restricted (g a : Claim W) : Claim W := fun w => g w ∧ a w
def Separates (g a b p : Claim W) : Prop :=
  Sat (Restricted g a) ∧ Pos (Restricted g a) p ∧
    (∃ w, g w ∧ b w ∧ ¬ p w)

theorem weakening_preserves_separation_exact (g a b p q : Claim W)
    (h : Weaker g p q) (hs : Separates g a b q) :
    Separates g a b p ↔ ∃ w, g w ∧ b w ∧ ¬ p w := by
  constructor
  · exact fun hp => hp.2.2
  · intro hw
    exact ⟨hs.1, fun w hwa => h w hwa.1 (hs.2.1 w hwa), hw⟩

theorem weakening_creates_separation_exact (g a b p q : Claim W)
    (h : Weaker g p q) (hs : Separates g a b p) :
    ¬ Separates g a b q ↔ Gap (Restricted g a) p q := by
  have hb : ∃ w, g w ∧ b w ∧ ¬ q w := by
    obtain ⟨w, hw, hb, hn⟩ := hs.2.2
    exact ⟨w, hw, hb, fun hq => hn (h w hw hq)⟩
  constructor
  · intro hn
    apply (positive_loss_exact (Restricted g a) p q hs.2.1).mp
    intro hq
    exact hn ⟨hs.1, hq, hb⟩
  · intro hg hq
    exact (positive_loss_exact (Restricted g a) p q hs.2.1).mpr hg hq.2.1

theorem weakening_erases_separation_exact (g a b p q : Claim W)
    (h : Weaker g p q) (hs : Separates g a b q) :
    ¬ Separates g a b p ↔ Pos (Restricted g b) p := by
  classical
  rw [weakening_preserves_separation_exact g a b p q h hs]
  constructor
  · intro hn w hw
    by_contra hp
    exact hn ⟨w, hw.1, hw.2, hp⟩
  · rintro hp ⟨w, hw, hb, hn⟩
    exact hn (hp w ⟨hw, hb⟩)

-- Concrete witnesses for all six allowed transitions, with a live base.
-- Three interpretations stand for truth patterns (p,q) = (0,0),(1,0),(1,1).
def P (w : Fin 3) : Prop := w ≠ 0
def Q (w : Fin 3) : Prop := w = 2
def Allowed (s : Finset (Fin 3)) : Claim (Fin 3) := fun w => w ∈ s

theorem example_weaker (s : Finset (Fin 3)) : Weaker (Allowed s) P Q := by
  intro w _ hw
  subst w
  change (2 : Fin 3) ≠ 0
  decide

theorem all_six_realizable :
    (Pos (Allowed {2}) P ∧ Pos (Allowed {2}) Q) ∧
    (Pos (Allowed {1,2}) P ∧ Open (Allowed {1,2}) Q) ∧
    (Pos (Allowed {1}) P ∧ Neg (Allowed {1}) Q) ∧
    (Open (Allowed {0,2}) P ∧ Open (Allowed {0,2}) Q) ∧
    (Open (Allowed {0,1}) P ∧ Neg (Allowed {0,1}) Q) ∧
    (Neg (Allowed {0}) P ∧ Neg (Allowed {0}) Q) := by
  unfold Pos Neg Entails Open Allowed P Q
  decide

end OIT.TargetSensitivity



/-! Cycle VI-2: relative commitment ordering.
Canonical representatives are truth sets on the subtype of admissible
interpretations, ordered by reverse inclusion. Equality of representatives
is exactly mutual relative entailment. This realizes the quotient without
introducing syntactic identity or assuming all semantic predicates are
FOL-definable. A FOL catalogue maps into this order, not necessarily onto it.
The order itself is standard; the audit supplies gap and comparison
certificates and connects them to VI-1. -/
namespace OIT.TargetSensitivity

variable {W : Type}

def Equivalent (g p q : Claim W) : Prop :=
  Weaker g p q ∧ Weaker g q p

def Strict (g p q : Claim W) : Prop :=
  Weaker g p q ∧ ¬ Weaker g q p

def Incomparable (g p q : Claim W) : Prop :=
  ¬ Weaker g p q ∧ ¬ Weaker g q p

theorem weaker_refl (g p : Claim W) : Weaker g p p :=
  fun _ _ hp => hp

theorem weaker_trans (g p q r : Claim W)
    (hpq : Weaker g p q) (hqr : Weaker g q r) : Weaker g p r :=
  fun w hw hr => hpq w hw (hqr w hw hr)

theorem equivalent_pointwise (g p q : Claim W) :
    Equivalent g p q ↔ ∀ w, g w → (p w ↔ q w) :=
  ⟨fun h w hw => ⟨h.2 w hw, h.1 w hw⟩,
   fun h => ⟨fun w hw => (h w hw).mpr, fun w hw => (h w hw).mp⟩⟩

abbrev Commitment (g : Claim W) := OrderDual (Set {w : W // g w})

def classOf (g p : Claim W) : Commitment g :=
  show Set {w : W // g w} from {w | p w.val}

theorem class_le_exact (g p q : Claim W) :
    classOf g p ≤ classOf g q ↔ Weaker g p q := by
  change (∀ ⦃x : {w : W // g w}⦄, q x.val → p x.val) ↔ Weaker g p q
  constructor
  · intro h w hw hq
    exact @h ⟨w, hw⟩ hq
  · intro h x hx
    exact h x.val x.property hx

theorem class_eq_exact (g p q : Claim W) :
    classOf g p = classOf g q ↔ Equivalent g p q := by
  constructor
  · intro h
    constructor
    · apply (class_le_exact g p q).mp
      rw [h]
    · apply (class_le_exact g q p).mp
      rw [h]
  · intro h
    exact le_antisymm ((class_le_exact g p q).mpr h.1)
      ((class_le_exact g q p).mpr h.2)

theorem class_surjective (g : Claim W) :
    Function.Surjective (classOf g) := by
  intro s
  let p : Claim W := fun w => ∃ h : g w, (⟨w, h⟩ : {w : W // g w}) ∈
    (show Set {w : W // g w} from s)
  refine ⟨p, ?_⟩
  apply Set.ext
  intro x
  change (∃ h : g x.val, (⟨x.val, h⟩ : {w : W // g w}) ∈
    (show Set {w : W // g w} from s)) ↔
    x ∈ (show Set {w : W // g w} from s)
  constructor
  · rintro ⟨h, hh⟩
    exact hh
  · intro hx
    exact ⟨x.property, hx⟩

theorem class_strict_exact (g p q : Claim W) :
    classOf g p < classOf g q ↔ Strict g p q := by
  constructor
  · intro h
    exact ⟨(class_le_exact g p q).mp (le_of_lt h),
      fun hr => (not_le_of_gt h) ((class_le_exact g q p).mpr hr)⟩
  · intro h
    apply lt_of_le_of_ne ((class_le_exact g p q).mpr h.1)
    intro he
    apply h.2
    exact (class_eq_exact g p q).mp he |>.2

theorem not_weaker_exact (g p q : Claim W) :
    ¬ Weaker g p q ↔ Gap g q p := by
  classical
  constructor
  · intro hn
    by_contra hg
    apply hn
    intro w hw hq
    by_contra hp
    exact hg ⟨w, hw, hq, hp⟩
  · rintro ⟨w, hw, hq, hp⟩ h
    exact hp (h w hw hq)

theorem strict_certificate (g p q : Claim W) :
    Strict g p q ↔ Weaker g p q ∧ Gap g p q :=
  ⟨fun h => ⟨h.1, (not_weaker_exact g q p).mp h.2⟩,
   fun h => ⟨h.1, (not_weaker_exact g q p).mpr h.2⟩⟩

theorem incomparable_certificate (g p q : Claim W) :
    Incomparable g p q ↔ Gap g p q ∧ Gap g q p :=
  ⟨fun h => ⟨(not_weaker_exact g q p).mp h.2, (not_weaker_exact g p q).mp h.1⟩,
   fun h => ⟨(not_weaker_exact g p q).mpr h.2, (not_weaker_exact g q p).mpr h.1⟩⟩

theorem four_comparisons (g p q : Claim W) :
    Equivalent g p q ∨ Strict g p q ∨ Strict g q p ∨ Incomparable g p q := by
  classical
  by_cases hp : Weaker g p q
  · by_cases hq : Weaker g q p
    · exact Or.inl ⟨hp, hq⟩
    · exact Or.inr (Or.inl ⟨hp, hq⟩)
  · by_cases hq : Weaker g q p
    · exact Or.inr (Or.inr (Or.inl ⟨hq, hp⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hp, hq⟩))

theorem equivalent_verdicts (g p q : Claim W) (h : Equivalent g p q) :
    (Pos g p ↔ Pos g q) ∧ (Neg g p ↔ Neg g q) ∧
      (Open g p ↔ Open g q) := by
  refine ⟨⟨positive_transfer g q p h.2, positive_transfer g p q h.1⟩,
    ⟨negative_transfer g p q h.1, negative_transfer g q p h.2⟩, ?_⟩
  constructor
  · rintro ⟨⟨u, hu, hp⟩, ⟨v, hv, hn⟩⟩
    exact ⟨⟨u, hu, h.2 u hu hp⟩, ⟨v, hv, fun hq => hn (h.1 v hv hq)⟩⟩
  · rintro ⟨⟨u, hu, hq⟩, ⟨v, hv, hn⟩⟩
    exact ⟨⟨u, hu, h.1 u hu hq⟩, ⟨v, hv, fun hp => hn (h.2 v hv hp)⟩⟩

-- Relative strength is exactly positive-verdict transfer over all
-- live refinements, including singleton semantic refinements.
-- Such refinements need not be expressible in a fixed FOL vocabulary.
theorem refinement_profile_exact (g p q : Claim W) :
    Weaker g p q ↔ ∀ a : Claim W, Sat (Restricted g a) →
      Pos (Restricted g a) q → Pos (Restricted g a) p := by
  constructor
  · intro h a _ hq w hw
    exact h w hw.1 (hq w hw)
  · intro h w hw hq
    let a : Claim W := fun v => v = w
    have hl : Sat (Restricted g a) := ⟨w, hw, rfl⟩
    have hp : Pos (Restricted g a) q := by
      intro v hv
      have he : v = w := hv.2
      subst v
      exact hq
    exact h a hl hp w ⟨hw, rfl⟩

theorem weaker_restrict (g a p q : Claim W) (h : Weaker g p q) :
    Weaker (Restricted g a) p q :=
  fun w hw hq => h w hw.1 hq

theorem strict_collapse_exact (g a p q : Claim W) (h : Weaker g p q) :
    Equivalent (Restricted g a) p q ↔ ¬ Gap (Restricted g a) p q := by
  classical
  constructor
  · rintro he ⟨w, hw, hp, hn⟩
    exact hn (he.2 w hw hp)
  · intro hn
    refine ⟨weaker_restrict g a p q h, ?_⟩
    by_contra hr
    exact hn ((not_weaker_exact (Restricted g a) q p).mp hr)

theorem strict_same_open_example :
    Strict (Allowed {0,1,2}) P Q ∧
      Open (Allowed {0,1,2}) P ∧ Open (Allowed {0,1,2}) Q := by
  refine ⟨(strict_certificate _ _ _).mpr ⟨example_weaker _, ?_⟩, ?_⟩
  · unfold Gap Allowed P Q
    decide
  · unfold Open Allowed P Q
    decide

theorem incomparable_same_open_example :
    Incomparable (fun _ : Bool => True) (fun w => w = true) (fun w => w = false) ∧
      Open (fun _ : Bool => True) (fun w => w = true) ∧
      Open (fun _ : Bool => True) (fun w => w = false) := by
  unfold Incomparable Weaker Open
  decide

end OIT.TargetSensitivity



/-! Cycle VI-3: conditional equivalence and finite bridge catalogues.
An equivalence bridge is live (nonempty restricted model class).
Minimality means inclusion-minimal relative to a supplied finite pool,
not minimum cardinality, independent warrant, or uniqueness.
The unrestricted weakest semantic bridge is the biconditional itself:
this is a characterization, not a justification for assuming it.
The finite-minimum argument follows the existing BaselineSensitivity
finite_minimal lemma, repeated for the standalone CI convention. -/
namespace OIT.TargetSensitivity

variable {W A : Type}

def Mismatch (p q : Claim W) (w : W) : Prop :=
  (p w ∧ ¬ q w) ∨ (q w ∧ ¬ p w)

def Refine (g : Claim W) (b : A → Claim W) (s : Finset A) : Claim W :=
  fun w => g w ∧ ∀ i ∈ s, b i w

def EquivSupport (g : Claim W) (b : A → Claim W)
    (s : Finset A) (p q : Claim W) : Prop :=
  Sat (Refine g b s) ∧ Equivalent (Refine g b s) p q

def MinimalEquiv (g : Claim W) (b : A → Claim W)
    (s : Finset A) (p q : Claim W) : Prop :=
  EquivSupport g b s p q ∧
    ∀ t : Finset A, t ⊂ s → ¬ EquivSupport g b t p q

theorem mismatch_exact (g p q : Claim W) :
    ¬ Equivalent g p q ↔ ∃ w, g w ∧ Mismatch p q w := by
  classical
  constructor
  · intro hn
    by_cases h : Weaker g p q
    · have hr : ¬ Weaker g q p := fun hq => hn ⟨h, hq⟩
      obtain ⟨w, hw, hp, hq⟩ := (not_weaker_exact g q p).mp hr
      exact ⟨w, hw, Or.inl ⟨hp, hq⟩⟩
    · obtain ⟨w, hw, hq, hp⟩ := (not_weaker_exact g p q).mp h
      exact ⟨w, hw, Or.inr ⟨hq, hp⟩⟩
  · rintro ⟨w, hw, hm⟩ he
    rcases hm with ⟨hp, hq⟩ | ⟨hq, hp⟩
    · exact hq (he.2 w hw hp)
    · exact hp (he.1 w hw hq)

theorem bridge_weakest_exact (g a p q : Claim W) :
    Equivalent (Restricted g a) p q ↔
      Weaker g (fun w => p w ↔ q w) a := by
  constructor
  · intro h w hg ha
    exact (equivalent_pointwise _ p q).mp h w ⟨hg, ha⟩
  · intro h
    apply (equivalent_pointwise _ p q).mpr
    intro w hw
    exact h w hw.1 hw.2

theorem bridge_live_exists (g p q : Claim W) :
    (∃ a : Claim W, Sat (Restricted g a) ∧ Equivalent (Restricted g a) p q) ↔
      ∃ w, g w ∧ (p w ↔ q w) := by
  constructor
  · rintro ⟨a, ⟨w, hw⟩, he⟩
    exact ⟨w, hw.1, (equivalent_pointwise _ p q).mp he w hw⟩
  · rintro ⟨w, hw, he⟩
    refine ⟨fun v => p v ↔ q v, ⟨w, hw, he⟩, ?_⟩
    exact (bridge_weakest_exact g _ p q).mpr (fun _ _ h => h)

theorem refine_antitone (g : Claim W) (b : A → Claim W)
    (s t : Finset A) (h : s ⊆ t) :
    Entails (Refine g b t) (Refine g b s) :=
  fun _ hw => ⟨hw.1, fun i hi => hw.2 i (h hi)⟩

theorem support_exact_cover (g : Claim W) (b : A → Claim W)
    (s : Finset A) (p q : Claim W) :
    EquivSupport g b s p q ↔
      Sat (Refine g b s) ∧
      ∀ w, g w → Mismatch p q w → ∃ i ∈ s, ¬ b i w := by
  classical
  constructor
  · rintro ⟨hl, he⟩
    refine ⟨hl, ?_⟩
    intro w hw hm
    by_contra hn
    have hb : ∀ i ∈ s, b i w := by
      intro i hi
      by_contra h
      exact hn ⟨i, hi, h⟩
    exact ((mismatch_exact _ p q).mpr ⟨w, ⟨hw, hb⟩, hm⟩) he
  · rintro ⟨hl, hc⟩
    refine ⟨hl, ?_⟩
    by_contra hn
    obtain ⟨w, hw, hm⟩ := (mismatch_exact _ p q).mp hn
    obtain ⟨i, hi, hni⟩ := hc w hw.1 hm
    exact hni (hw.2 i hi)

theorem support_transfer_if_live (g : Claim W) (b : A → Claim W)
    (s t : Finset A) (p q : Claim W) (h : s ⊆ t)
    (hs : EquivSupport g b s p q) (hl : Sat (Refine g b t)) :
    EquivSupport g b t p q := by
  refine ⟨hl, ?_⟩
  apply (equivalent_pointwise _ p q).mpr
  intro w hw
  exact (equivalent_pointwise _ p q).mp hs.2 w
    (refine_antitone g b s t h w hw)

theorem minimal_equiv_exists (g : Claim W) (b : A → Claim W)
    (pool : Finset A) (p q : Claim W) (hp : EquivSupport g b pool p q) :
    ∃ s : Finset A, s ⊆ pool ∧ MinimalEquiv g b s p q := by
  classical
  have hex : ∃ n : ℕ, ∃ s : Finset A, s ⊆ pool ∧
      EquivSupport g b s p q ∧ s.card = n :=
    ⟨pool.card, pool, fun _ ha => ha, hp, rfl⟩
  obtain ⟨s, hs, he, hc⟩ := Nat.find_spec hex
  refine ⟨s, hs, he, ?_⟩
  intro t ht hpt
  have hle : Nat.find hex ≤ t.card :=
    Nat.find_min' hex ⟨t, fun a ha => hs (ht.subset ha), hpt, rfl⟩
  have hlt := Finset.card_lt_card ht
  rw [hc] at hlt
  exact (Nat.not_lt_of_ge hle) hlt

theorem minimal_equiv_countermodels (g : Claim W) (b : A → Claim W)
    (s : Finset A) (p q : Claim W) :
    MinimalEquiv g b s p q ↔ EquivSupport g b s p q ∧
      ∀ t : Finset A, t ⊂ s → ∃ w, Refine g b t w ∧ Mismatch p q w := by
  classical
  constructor
  · rintro ⟨hs, hm⟩
    refine ⟨hs, ?_⟩
    intro t ht
    obtain ⟨w, hw⟩ := hs.1
    apply (mismatch_exact _ p q).mp
    intro he
    exact hm t ht ⟨⟨w, refine_antitone g b t s ht.subset w hw⟩, he⟩
  · rintro ⟨hs, hm⟩
    refine ⟨hs, ?_⟩
    intro t ht he
    exact (mismatch_exact _ p q).mpr (hm t ht) he.2

-- A private mismatch witness for each indispensable bridge: all other
-- selected bridges hold there; this bridge excludes that interpretation.
theorem minimal_private_witness (g : Claim W) (b : A → Claim W)
    (s : Finset A) (p q : Claim W) (hm : MinimalEquiv g b s p q)
    (i : A) (hi : i ∈ s) :
    ∃ w, g w ∧ Mismatch p q w ∧ ¬ b i w ∧
      ∀ j ∈ s, j ≠ i → b j w := by
  classical
  obtain ⟨w, hw, hmis⟩ :=
    ((minimal_equiv_countermodels g b s p q).mp hm).2
      (s.erase i) (Finset.erase_ssubset hi)
  have hn : ¬ b i w := by
    intro hb
    have hs : Refine g b s w := by
      refine ⟨hw.1, ?_⟩
      intro j hj
      by_cases he : j = i
      · subst j
        exact hb
      · exact hw.2 j (Finset.mem_erase.mpr ⟨he, hj⟩)
    exact (mismatch_exact _ p q).mpr ⟨w, hs, hmis⟩ hm.1.2
  exact ⟨w, hw.1, hmis, hn, fun j hj hji =>
    hw.2 j (Finset.mem_erase.mpr ⟨hji, hj⟩)⟩

theorem private_witnesses_minimal (g : Claim W) (b : A → Claim W)
    (s : Finset A) (p q : Claim W) (hs : EquivSupport g b s p q)
    (hp : ∀ i ∈ s, ∃ w, g w ∧ Mismatch p q w ∧ ¬ b i w ∧
      ∀ j ∈ s, j ≠ i → b j w) :
    MinimalEquiv g b s p q := by
  classical
  apply (minimal_equiv_countermodels g b s p q).mpr
  refine ⟨hs, ?_⟩
  intro t ht
  have hns : ¬ s ⊆ t := by
    intro h
    exact (not_le_of_gt (show t < s from ht)) (show s ≤ t from h)
  have hex : ∃ i, i ∈ s ∧ i ∉ t := by
    by_contra hn
    apply hns
    intro i hi
    by_contra hit
    exact hn ⟨i, hi, hit⟩
  obtain ⟨i, hi, hit⟩ := hex
  obtain ⟨w, hw, hmis, _, hall⟩ := hp i hi
  refine ⟨w, ⟨hw, ?_⟩, hmis⟩
  intro j hj
  exact hall j (ht.subset hj) (fun he => hit (he ▸ hj))

-- Multiple inclusion-minimal alternatives need not be compatible.
-- With P and Q from VI-1, one bridge keeps only world 0, the other
-- keeps only world 2. Each excludes the mismatch world 1.
def Alternative (i : Bool) (w : Fin 3) : Prop :=
  if i then w = 2 else w = 0

theorem alternative_live_supports :
    EquivSupport (Allowed {0,1,2}) Alternative {false} P Q ∧
    EquivSupport (Allowed {0,1,2}) Alternative {true} P Q ∧
    ¬ Sat (Refine (Allowed {0,1,2}) Alternative {false,true}) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · refine ⟨0, ?_, ?_⟩
      · change (0 : Fin 3) ∈ ({0,1,2} : Finset (Fin 3))
        decide
      · intro i hi
        have he : i = false := Finset.mem_singleton.mp hi
        subst i
        simp [Alternative]
    · apply (equivalent_pointwise _ P Q).mpr
      intro w hw
      have he : w = 0 := by
        have h := hw.2 false (by simp)
        simpa [Alternative] using h
      subst w
      unfold P Q
      decide
  · constructor
    · refine ⟨2, ?_, ?_⟩
      · change (2 : Fin 3) ∈ ({0,1,2} : Finset (Fin 3))
        decide
      · intro i hi
        have he : i = true := Finset.mem_singleton.mp hi
        subst i
        simp [Alternative]
    · apply (equivalent_pointwise _ P Q).mpr
      intro w hw
      have he : w = 2 := by
        have h := hw.2 true (by simp)
        simpa [Alternative] using h
      subst w
      unfold P Q
      decide
  · rintro ⟨w, hw⟩
    have h0 : w = 0 := by
      have h := hw.2 false (by simp)
      simpa [Alternative] using h
    have h2 : w = 2 := by
      have h := hw.2 true (by simp)
      simpa [Alternative] using h
    exact (by decide : (0 : Fin 3) ≠ 2) (h0.symm.trans h2)

theorem alternative_empty_fails :
    ¬ EquivSupport (Allowed {0,1,2}) Alternative ∅ P Q := by
  unfold EquivSupport Sat Equivalent Weaker Refine Allowed Alternative P Q
  decide

-- The stronger nontrivial condition keeps both truth polarities alive,
-- not merely a single common truth value.
def NontrivialEquiv (g : Claim W) (b : A → Claim W)
    (s : Finset A) (p q : Claim W) : Prop :=
  EquivSupport g b s p q ∧ Open (Refine g b s) p

theorem nontrivial_symmetric (g : Claim W) (b : A → Claim W)
    (s : Finset A) (p q : Claim W) :
    NontrivialEquiv g b s p q ↔ NontrivialEquiv g b s q p := by
  constructor
  · rintro ⟨⟨hl, he⟩, ho⟩
    exact ⟨⟨hl, he.2, he.1⟩, (equivalent_verdicts _ p q he).2.2.mp ho⟩
  · rintro ⟨⟨hl, he⟩, ho⟩
    exact ⟨⟨hl, he.2, he.1⟩, (equivalent_verdicts _ q p he).2.2.mp ho⟩

theorem nontrivial_alternatives_fail :
    ¬ NontrivialEquiv (Allowed {0,1,2}) Alternative {false} P Q ∧
    ¬ NontrivialEquiv (Allowed {0,1,2}) Alternative {true} P Q := by
  constructor
  · intro h
    obtain ⟨w, hw, hp⟩ := h.2.1
    have he : w = 0 := by
      have h' := hw.2 false (by simp)
      simpa [Alternative] using h'
    exact hp he
  · intro h
    obtain ⟨w, hw, hn⟩ := h.2.2
    have he : w = 2 := by
      have h' := hw.2 true (by simp)
      simpa [Alternative] using h'
    subst w
    apply hn
    change (2 : Fin 3) ≠ 0
    decide

end OIT.TargetSensitivity



/-! VI-4 integration with the exact previously verified definitions.
The source snapshots above are included only for standalone compilation.
No new eligibility, evidence, or epistemic warrant is inferred.
Global equivalence does not by itself preserve each live cell when
additional bridges are imposed. The latter is an explicit condition. -/
namespace OIT.TargetSensitivityIntegration

open OIT.TargetSensitivity
open OIT.UnifiedFramework (Baseline Cell Envelope Positive Possible Robust
  own_model_in_cell robust_envelope_exact)
variable {C I W A : Type}

theorem local_positive_exact (b : Baseline C I W) (c : C) (p : Claim W) :
    Positive b c p ↔ b.admit c ∧ Pos (Cell b c) p := Iff.rfl

theorem local_open_exact (b : Baseline C I W) (c : C) (p : Claim W) :
    OIT.UnifiedFramework.Open b c p ↔ b.admit c ∧ Open (Cell b c) p := Iff.rfl

theorem envelope_order_exact (b : Baseline C I W) (p q : Claim W) :
    Weaker (Envelope b) p q ↔
      ∀ c, b.admit c → Weaker (Cell b c) p q := by
  constructor
  · intro h c _ w hw hq
    obtain ⟨d, hd, _, hm⟩ := hw
    exact h w ⟨d, hd, hm⟩ hq
  · intro h w hw hq
    obtain ⟨c, hc, hm⟩ := hw
    exact h c hc w (own_model_in_cell b c w hc hm) hq

theorem envelope_equivalence_exact (b : Baseline C I W) (p q : Claim W) :
    Equivalent (Envelope b) p q ↔
      ∀ c, b.admit c → Equivalent (Cell b c) p q := by
  constructor
  · intro h c hc
    exact ⟨(envelope_order_exact b p q).mp h.1 c hc,
      (envelope_order_exact b q p).mp h.2 c hc⟩
  · intro h
    exact ⟨(envelope_order_exact b p q).mpr (fun c hc => (h c hc).1),
      (envelope_order_exact b q p).mpr (fun c hc => (h c hc).2)⟩

theorem envelope_gap_exact (b : Baseline C I W) (p q : Claim W) :
    Gap (Envelope b) p q ↔ ∃ c, b.admit c ∧ Gap (Cell b c) p q := by
  constructor
  · rintro ⟨w, ⟨c, hc, hm⟩, hp, hn⟩
    exact ⟨c, hc, w, own_model_in_cell b c w hc hm, hp, hn⟩
  · rintro ⟨c, _, w, ⟨d, hd, _, hm⟩, hp, hn⟩
    exact ⟨w, ⟨d, hd, hm⟩, hp, hn⟩

theorem robust_target_transfer (b : Baseline C I W) (p q : Claim W)
    (h : Weaker (Envelope b) p q) : Robust b q → Robust b p := by
  intro hq
  obtain ⟨hl, hp⟩ := (robust_envelope_exact b q).mp hq
  exact (robust_envelope_exact b p).mpr ⟨hl, positive_transfer _ p q h hp⟩

theorem possible_target_transfer (b : Baseline C I W) (p q : Claim W)
    (h : Weaker (Envelope b) p q) : Possible b q → Possible b p := by
  rintro ⟨c, hc, hq⟩
  exact ⟨c, hc, positive_transfer _ p q ((envelope_order_exact b p q).mp h c hc) hq⟩

theorem local_verdicts_invariant (b : Baseline C I W) (p q : Claim W)
    (h : Equivalent (Envelope b) p q) (c : C) (hc : b.admit c) :
    (Positive b c p ↔ Positive b c q) ∧
    (Positive b c (fun w => ¬ p w) ↔ Positive b c (fun w => ¬ q w)) ∧
    (OIT.UnifiedFramework.Open b c p ↔ OIT.UnifiedFramework.Open b c q) := by
  obtain ⟨hp, hn, ho⟩ :=
    equivalent_verdicts _ p q ((envelope_equivalence_exact b p q).mp h c hc)
  exact ⟨⟨fun x => ⟨x.1, hp.mp x.2⟩, fun x => ⟨x.1, hp.mpr x.2⟩⟩,
    ⟨fun x => ⟨x.1, hn.mp x.2⟩, fun x => ⟨x.1, hn.mpr x.2⟩⟩,
    ⟨fun x => ⟨x.1, ho.mp x.2⟩, fun x => ⟨x.1, ho.mpr x.2⟩⟩⟩

theorem local_bridge_support_exact (b : Baseline C I W) (c : C)
    (bridge : A → Claim W) (s : Finset A) (p q : Claim W) :
    OIT.BaselineSensitivity.Support b c bridge s (fun w => p w ↔ q w) ↔
      b.admit c ∧ EquivSupport (Cell b c) bridge s p q := by
  constructor
  · rintro ⟨hc, hl, he⟩
    exact ⟨hc, hl, (equivalent_pointwise _ p q).mpr he⟩
  · rintro ⟨hc, hl, he⟩
    exact ⟨hc, hl, (equivalent_pointwise _ p q).mp he⟩

theorem local_bridge_minimal_exact (b : Baseline C I W) (c : C)
    (bridge : A → Claim W) (s : Finset A) (p q : Claim W) :
    OIT.BaselineSensitivity.Minimal b c bridge s (fun w => p w ↔ q w) ↔
      b.admit c ∧ MinimalEquiv (Cell b c) bridge s p q := by
  constructor
  · rintro ⟨hs, hm⟩
    obtain ⟨hc, he⟩ := (local_bridge_support_exact b c bridge s p q).mp hs
    refine ⟨hc, he, ?_⟩
    intro t ht h
    exact hm t ht ((local_bridge_support_exact b c bridge t p q).mpr ⟨hc, h⟩)
  · rintro ⟨hc, hs, hm⟩
    refine ⟨(local_bridge_support_exact b c bridge s p q).mpr ⟨hc, hs⟩, ?_⟩
    intro t ht h
    exact hm t ht ((local_bridge_support_exact b c bridge t p q).mp h).2

def EveryCellLive (b : Baseline C I W) (bridge : A → Claim W)
    (s : Finset A) : Prop :=
  ∀ c, b.admit c → Sat (Refine (Cell b c) bridge s)

def AllCellSupport (b : Baseline C I W) (bridge : A → Claim W)
    (s : Finset A) (p q : Claim W) : Prop :=
  (∃ c, b.admit c) ∧
    ∀ c, b.admit c → EquivSupport (Cell b c) bridge s p q

theorem refined_envelope_equivalence (b : Baseline C I W)
    (bridge : A → Claim W) (s : Finset A) (p q : Claim W) :
    Equivalent (Refine (Envelope b) bridge s) p q ↔
      ∀ c, b.admit c → Equivalent (Refine (Cell b c) bridge s) p q := by
  constructor
  · intro h c _ 
    apply (equivalent_pointwise _ p q).mpr
    intro w hw
    obtain ⟨d, hd, _, hm⟩ := hw.1
    exact (equivalent_pointwise _ p q).mp h w ⟨⟨d, hd, hm⟩, hw.2⟩
  · intro h
    apply (equivalent_pointwise _ p q).mpr
    intro w hw
    obtain ⟨c, hc, hm⟩ := hw.1
    exact (equivalent_pointwise _ p q).mp (h c hc) w
      ⟨own_model_in_cell b c w hc hm, hw.2⟩

theorem all_cell_support_exact (b : Baseline C I W) (bridge : A → Claim W)
    (s : Finset A) (p q : Claim W) :
    AllCellSupport b bridge s p q ↔
      EquivSupport (Envelope b) bridge s p q ∧ EveryCellLive b bridge s := by
  constructor
  · rintro ⟨⟨c, hc⟩, h⟩
    obtain ⟨w, hw⟩ := (h c hc).1
    obtain ⟨d, hd, _, hm⟩ := hw.1
    exact ⟨⟨⟨w, ⟨d, hd, hm⟩, hw.2⟩,
      (refined_envelope_equivalence b bridge s p q).mpr (fun k hk => (h k hk).2)⟩,
      fun k hk => (h k hk).1⟩
  · rintro ⟨⟨⟨w, hw⟩, he⟩, hl⟩
    obtain ⟨c, hc, _⟩ := hw.1
    exact ⟨⟨c, hc⟩, fun k hk =>
      ⟨hl k hk, (refined_envelope_equivalence b bridge s p q).mp he k hk⟩⟩

-- Explicit example: globally live bridge kills an entire evidence cell.
def SplitBaseline : Baseline Bool Unit Bool where
  admit := fun _ => True
  evidence := fun _ c => c = true
  active := fun _ => True
  models := fun c w => w = c
  live := fun c _ => ⟨c, rfl⟩

def KeepFalse (_ : Unit) (w : Bool) : Prop := w = false

theorem split_cell_exact (c w : Bool) : Cell SplitBaseline c w ↔ w = c := by
  constructor
  · rintro ⟨d, _, he, hw⟩
    have h : (c = true ↔ d = true) := he () trivial
    have hd : d = c := by
      cases c <;> cases d <;> simp_all
    exact hw.trans hd
  · intro hw
    exact own_model_in_cell SplitBaseline c w trivial hw

theorem global_support_can_erase_cell :
    EquivSupport (Envelope SplitBaseline) KeepFalse {()}
      (fun w => w = true) (fun _ => False) ∧
    ¬ EveryCellLive SplitBaseline KeepFalse {()} := by
  constructor
  · constructor
    · refine ⟨false, ⟨false, trivial, rfl⟩, ?_⟩
      intro i _
      rfl
    · apply (equivalent_pointwise _ _ _).mpr
      intro w hw
      have he : w = false := hw.2 () (by simp)
      subst w
      simp
  · intro h
    obtain ⟨w, hw⟩ := h true trivial
    have ht : w = true := (split_cell_exact true w).mp hw.1
    have hf : w = false := hw.2 () (by simp)
    exact Bool.noConfusion (ht.symm.trans hf)

end OIT.TargetSensitivityIntegration

#print axioms OIT.TargetSensitivityIntegration.local_positive_exact
#print axioms OIT.TargetSensitivityIntegration.local_open_exact
#print axioms OIT.TargetSensitivityIntegration.envelope_order_exact
#print axioms OIT.TargetSensitivityIntegration.envelope_equivalence_exact
#print axioms OIT.TargetSensitivityIntegration.envelope_gap_exact
#print axioms OIT.TargetSensitivityIntegration.robust_target_transfer
#print axioms OIT.TargetSensitivityIntegration.possible_target_transfer
#print axioms OIT.TargetSensitivityIntegration.local_verdicts_invariant
#print axioms OIT.TargetSensitivityIntegration.local_bridge_support_exact
#print axioms OIT.TargetSensitivityIntegration.local_bridge_minimal_exact
#print axioms OIT.TargetSensitivityIntegration.refined_envelope_equivalence
#print axioms OIT.TargetSensitivityIntegration.all_cell_support_exact
#print axioms OIT.TargetSensitivityIntegration.split_cell_exact
#print axioms OIT.TargetSensitivityIntegration.global_support_can_erase_cell
