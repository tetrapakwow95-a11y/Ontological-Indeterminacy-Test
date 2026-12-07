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

#print axioms OIT.CentralMetaTheorem.grounded_anchor_exists
#print axioms OIT.CentralMetaTheorem.fiber_choice
#print axioms OIT.CentralMetaTheorem.licensed_exact
#print axioms OIT.CentralMetaTheorem.unlicensed_exact
#print axioms OIT.CentralMetaTheorem.bilateral_exact
#print axioms OIT.CentralMetaTheorem.choice_has_live_world
#print axioms OIT.CentralMetaTheorem.licensed_requires_anchor
#print axioms OIT.CentralMetaTheorem.no_anchors_no_license
#print axioms OIT.CentralMetaTheorem.central_oit
#print axioms OIT.CentralMetaTheorem.bridge_burden
#print axioms OIT.CentralMetaTheorem.license_monotone_evidence
#print axioms OIT.CentralMetaTheorem.bool_eligible
#print axioms OIT.CentralMetaTheorem.bool_agree
#print axioms OIT.CentralMetaTheorem.bool_mixed
#print axioms OIT.CentralMetaTheorem.central_nonvacuous_example
#print axioms OIT.CentralMetaTheorem.fine_agreement
#print axioms OIT.CentralMetaTheorem.fine_positive
#print axioms OIT.CentralMetaTheorem.fine_negative
#print axioms OIT.CentralMetaTheorem.not_universal_skepticism

#print axioms OIT.UnifiedFramework.own_model_in_cell
#print axioms OIT.UnifiedFramework.cell_live
#print axioms OIT.UnifiedFramework.cell_equivalent
#print axioms OIT.UnifiedFramework.possible_central_exact
#print axioms OIT.UnifiedFramework.open_central_exact
#print axioms OIT.UnifiedFramework.bilateral_exact
#print axioms OIT.UnifiedFramework.local_exclusive
#print axioms OIT.UnifiedFramework.open_blocks_positive
#print axioms OIT.UnifiedFramework.open_blocks_negative
#print axioms OIT.UnifiedFramework.local_trichotomy
#print axioms OIT.UnifiedFramework.robust_envelope_exact
#print axioms OIT.UnifiedFramework.robust_implies_possible
#print axioms OIT.UnifiedFramework.intra_implies_open
#print axioms OIT.UnifiedFramework.inter_implies_open
#print axioms OIT.UnifiedFramework.open_decomposition
#print axioms OIT.UnifiedFramework.partition_refinement
#print axioms OIT.UnifiedFramework.positive_transfer
#print axioms OIT.UnifiedFramework.robust_partition_invariant
#print axioms OIT.UnifiedFramework.empty_family_abstains
#print axioms OIT.UnifiedFramework.family_not_both
#print axioms OIT.UnifiedFramework.family_restriction

#print axioms OIT.BaselineSensitivity.restricted_antitone
#print axioms OIT.BaselineSensitivity.empty_restriction
#print axioms OIT.BaselineSensitivity.empty_support_exact
#print axioms OIT.BaselineSensitivity.support_transfer_if_live
#print axioms OIT.BaselineSensitivity.inconsistent_not_support
#print axioms OIT.BaselineSensitivity.opposite_support_exclusive
#print axioms OIT.BaselineSensitivity.finite_minimal
#print axioms OIT.BaselineSensitivity.minimal_exists
#print axioms OIT.BaselineSensitivity.minimal_countermodels
#print axioms OIT.BaselineSensitivity.family_minimal_exists
#print axioms OIT.BaselineSensitivity.family_support_restriction
#print axioms OIT.BaselineSensitivity.family_minimal_countermodels
#print axioms OIT.BaselineSensitivity.toy_cell
#print axioms OIT.BaselineSensitivity.toy_joint_support
#print axioms OIT.BaselineSensitivity.toy_first_not_enough
#print axioms OIT.BaselineSensitivity.toy_second_not_enough
#print axioms OIT.BaselineSensitivity.toy_second_enough_on_stronger
#eval Lean.versionString
