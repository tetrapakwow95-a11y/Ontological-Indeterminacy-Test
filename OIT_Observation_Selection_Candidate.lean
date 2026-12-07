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

namespace OIT.GeneralIndividuationAudit

structure Profile (A : Type) where
  act : A → Prop
  diff : A → A → Prop -- diff d x: d is a difference in x
  recv : A → A → Prop -- recv x r: x is received in r

def Added {A : Type} (m : Profile A) (x : A) : Prop := ∃ d, m.diff d x
def Received {A : Type} (m : Profile A) (x : A) : Prop := ∃ r, m.recv x r
def PE {A : Type} (m : Profile A) (x : A) : Prop :=
  m.act x ∧ ¬ Added m x ∧ ¬ Received m x

def Modes {A : Type} (m : Profile A) (x y : A) : Prop :=
  (Added m x ∨ Added m y) ∨
  (∃ r s, m.recv x r ∧ m.recv y s ∧ r ≠ s) ∨
  ((¬ Received m x ∧ Received m y) ∨ (¬ Received m y ∧ Received m x))

def Separates {A : Type} (m : Profile A) (g x y : A) : Prop :=
  ((m.diff g x ∧ ¬ m.diff g y) ∨ (m.diff g y ∧ ¬ m.diff g x)) ∨
  ((m.recv x g ∧ ¬ m.recv y g) ∨ (m.recv y g ∧ ¬ m.recv x g))

def DistinctProfiles {A : Type} (m : Profile A) (x y : A) : Prop :=
  ∃ g, Separates m g x y

def General {A : Type} (m : Profile A) (Q : A → A → Prop) : Prop :=
  ∀ x y, m.act x → m.act y → x ≠ y → Q x y

def Comp {A : Type} (m : Profile A) (Q : A → A → Prop) : Prop :=
  ∀ x y, m.act x → m.act y → ¬ PE m x → ¬ PE m y → x ≠ y → Q x y

def Unique {A : Type} (m : Profile A) : Prop :=
  ∀ x y, PE m x → PE m y → x = y

def P {A : Type} (m : Profile A) : Prop := General m (Modes m)
def Pstar {A : Type} (m : Profile A) : Prop := General m (DistinctProfiles m)
def Pcomp {A : Type} (m : Profile A) : Prop := Comp m (Modes m)
def PstarComp {A : Type} (m : Profile A) : Prop := Comp m (DistinctProfiles m)

theorem pure_no_modes {A : Type} (m : Profile A) (x y : A)
    (hx : PE m x) (hy : PE m y) : ¬ Modes m x y := by
  rintro (h | h | h)
  · exact h.elim hx.2.1 hy.2.1
  · obtain ⟨r, s, hr, _, _⟩ := h
    exact hx.2.2 ⟨r, hr⟩
  · rcases h with h | h
    · exact hy.2.2 h.2
    · exact hx.2.2 h.2

theorem pure_no_separation {A : Type} (m : Profile A) (x y : A)
    (hx : PE m x) (hy : PE m y) : ¬ DistinctProfiles m x y := by
  rintro ⟨g, h⟩
  rcases h with (h | h) | (h | h)
  · exact hx.2.1 ⟨g, h.1⟩
  · exact hy.2.1 ⟨g, h.1⟩
  · exact hx.2.2 ⟨g, h.1⟩
  · exact hy.2.2 ⟨g, h.1⟩

theorem nonpure_has_feature {A : Type} (m : Profile A) (x : A)
    (ha : m.act x) (hn : ¬ PE m x) : Added m x ∨ Received m x := by
  classical
  by_cases hd : Added m x
  · exact Or.inl hd
  by_cases hr : Received m x
  · exact Or.inr hr
  exact (hn ⟨ha, hd, hr⟩).elim

theorem separates_symm {A : Type} (m : Profile A) (g x y : A) :
    Separates m g x y → Separates m g y x := by
  intro h
  rcases h with (h | h) | (h | h)
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

theorem profile_symm {A : Type} (m : Profile A) (x y : A) :
    DistinctProfiles m x y → DistinctProfiles m y x := by
  rintro ⟨g, hg⟩
  exact ⟨g, separates_symm m g x y hg⟩

theorem mixed_profiles {A : Type} (m : Profile A) (x y : A)
    (hx : PE m x) (hy : m.act y) (hn : ¬ PE m y) : DistinctProfiles m x y := by
  rcases nonpure_has_feature m y hy hn with ⟨d, hd⟩ | ⟨r, hr⟩
  · exact ⟨d, Or.inl (Or.inr ⟨hd, fun h => hx.2.1 ⟨d, h⟩⟩)⟩
  · exact ⟨r, Or.inr (Or.inr ⟨hr, fun h => hx.2.2 ⟨r, h⟩⟩)⟩

theorem profiles_imply_modes {A : Type} (m : Profile A) (x y : A) :
    DistinctProfiles m x y → Modes m x y := by
  classical
  rintro ⟨g, h⟩
  rcases h with (h | h) | (h | h)
  · exact Or.inl (Or.inl ⟨g, h.1⟩)
  · exact Or.inl (Or.inr ⟨g, h.1⟩)
  · by_cases hy : Received m y
    · obtain ⟨s, hs⟩ := hy
      exact Or.inr (Or.inl ⟨g, s, h.1, hs, fun e => h.2 (e.symm ▸ hs)⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨hy, ⟨g, h.1⟩⟩))
  · by_cases hx : Received m x
    · obtain ⟨r, hr⟩ := hx
      exact Or.inr (Or.inl ⟨r, g, hr, h.1, fun e => h.2 (e ▸ hr)⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hx, ⟨g, h.1⟩⟩))

theorem split_general {A : Type} (m : Profile A) (Q : A → A → Prop)
    (block : ∀ x y, PE m x → PE m y → ¬ Q x y)
    (mixedL : ∀ x y, PE m x → m.act y → ¬ PE m y → Q x y)
    (mixedR : ∀ x y, m.act x → ¬ PE m x → PE m y → Q x y) :
    General m Q ↔ Comp m Q ∧ Unique m := by
  classical
  constructor
  · intro h
    refine ⟨fun x y hx hy _ _ hn => h x y hx hy hn, ?_⟩
    intro x y hx hy
    by_contra hn
    exact block x y hx hy (h x y hx.1 hy.1 hn)
  · rintro ⟨hc, hu⟩ x y hx hy hn
    by_cases px : PE m x
    · by_cases py : PE m y
      · exact (hn (hu x y px py)).elim
      · exact mixedL x y px hy py
    · by_cases py : PE m y
      · exact mixedR x y hx px py
      · exact hc x y hx hy px py hn

theorem modes_split {A : Type} (m : Profile A) : P m ↔ Pcomp m ∧ Unique m := by
  exact split_general m (Modes m) (pure_no_modes m)
    (fun x y hx hy hn => profiles_imply_modes m x y (mixed_profiles m x y hx hy hn))
    (fun x y hx hn hy => profiles_imply_modes m x y
      (profile_symm m y x (mixed_profiles m y x hy hx hn)))

theorem pstar_split {A : Type} (m : Profile A) : Pstar m ↔ PstarComp m ∧ Unique m := by
  exact split_general m (DistinctProfiles m) (pure_no_separation m) (mixed_profiles m)
    (fun x y hx hn hy => profile_symm m y x (mixed_profiles m y x hy hx hn))

theorem pstar_implies_p {A : Type} (m : Profile A) (h : Pstar m) : P m := by
  intro x y hx hy hn
  exact profiles_imply_modes m x y (h x y hx hy hn)

theorem bridge_equivalence_relative {A : Type} (m : Profile A) (hc : PstarComp m) :
    (PstarComp m → Unique m) ↔ Unique m :=
  ⟨fun h => h hc, fun h _ => h⟩

-- Nonvacuous mixed model: two pure acts, two nonpure acts with distinct profiles.
def four : Profile (Fin 4) where
  act := fun _ => True
  diff := fun d x => d = x ∧ x ≠ 0 ∧ x ≠ 1
  recv := fun _ _ => False

theorem four_pure (x : Fin 4) : PE four x ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    classical
    by_cases h0 : x = 0
    · exact Or.inl h0
    by_cases h1 : x = 1
    · exact Or.inr h1
    exact (h.2.1 ⟨x, rfl, h0, h1⟩).elim
  · intro h
    refine ⟨True.intro, ?_, ?_⟩
    · rintro ⟨d, hd⟩
      exact h.elim hd.2.1 hd.2.2
    · rintro ⟨r, hr⟩
      exact hr

theorem four_comp : PstarComp four := by
  intro x y _ _ hx _ hn
  have h0 : x ≠ 0 := fun e => hx ((four_pure x).2 (Or.inl e))
  have h1 : x ≠ 1 := fun e => hx ((four_pure x).2 (Or.inr e))
  refine ⟨x, Or.inl (Or.inl ⟨⟨rfl, h0, h1⟩, ?_⟩)⟩
  intro h
  exact hn h.1

theorem four_not_unique : ¬ Unique four := by
  intro h
  exact (by decide : (0 : Fin 4) ≠ 1)
    (h 0 1 ((four_pure 0).2 (Or.inl rfl)) ((four_pure 1).2 (Or.inr rfl)))

theorem four_nonvacuous : ∃ x y, four.act x ∧ four.act y ∧
    ¬ PE four x ∧ ¬ PE four y ∧ x ≠ y := by
  refine ⟨2, 3, True.intro, True.intro, ?_, ?_, by decide⟩
  · intro h
    rcases (four_pure 2).1 h with h | h
    · exact (by decide : (2 : Fin 4) ≠ 0) h
    · exact (by decide : (2 : Fin 4) ≠ 1) h
  · intro h
    rcases (four_pure 3).1 h with h | h
    · exact (by decide : (3 : Fin 4) ≠ 0) h
    · exact (by decide : (3 : Fin 4) ≠ 1) h

theorem four_modes_comp : Pcomp four := by
  intro x y hx hy nx ny hn
  exact profiles_imply_modes four x y (four_comp x y hx hy nx ny hn)

theorem comp_not_unique : PstarComp four ∧ Pcomp four ∧ ¬ Unique four ∧
    ¬ Pstar four ∧ ¬ P four :=
  ⟨four_comp, four_modes_comp, four_not_unique,
   fun h => four_not_unique ((pstar_split four).1 h).2,
   fun h => four_not_unique ((modes_split four).1 h).2⟩

-- One pure act and two nonpure acts sharing a profile: P holds but Pstar fails.
def shared : Profile (Fin 3) where
  act := fun _ => True
  diff := fun _ x => x ≠ 0
  recv := fun _ _ => False

theorem shared_pure (x : Fin 3) : PE shared x ↔ x = 0 := by
  constructor
  · intro h
    classical
    by_contra hn
    exact h.2.1 ⟨0, hn⟩
  · intro h
    exact ⟨True.intro, fun ⟨_, hd⟩ => hd h, fun ⟨_, hr⟩ => hr⟩

theorem shared_unique : Unique shared := by
  intro x y hx hy
  exact ((shared_pure x).1 hx).trans ((shared_pure y).1 hy).symm

theorem shared_p : P shared := by
  intro x y _ _ hn
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun e => hn (hx.trans e.symm)
    exact Or.inl (Or.inr ⟨0, hy⟩)
  · exact Or.inl (Or.inl ⟨0, hx⟩)

theorem shared_not_pstar : ¬ Pstar shared := by
  intro h
  obtain ⟨g, hg⟩ := h 1 2 True.intro True.intro (by decide)
  rcases hg with (hg | hg) | (hg | hg)
  · exact hg.2 (by decide : (2 : Fin 3) ≠ 0)
  · exact hg.2 (by decide : (1 : Fin 3) ≠ 0)
  · exact hg.1
  · exact hg.1

theorem strict_strength : P shared ∧ Unique shared ∧ ¬ Pstar shared :=
  ⟨shared_p, shared_unique, shared_not_pstar⟩

-- PSR audit. Facts and grounds are first-order object codes in this proxy.
def S0 {A : Type} (m : Profile A) (Dn : A → A → A → Prop) : Prop :=
  ∀ x y, m.act x → m.act y → x ≠ y → ∃ f, Dn f x y

def S1 {A : Type} (Dn : A → A → A → Prop) (Gd : A → A → Prop) : Prop :=
  ∀ f x y, Dn f x y → ∃ g, Gd g f

def S2 {A : Type} (m : Profile A) (Dn : A → A → A → Prop) (Gd : A → A → Prop) : Prop :=
  ∀ x y f g, m.act x → m.act y → Dn f x y → Gd g f → Separates m g x y

theorem psr_with_bridge {A : Type} (m : Profile A) (Dn : A → A → A → Prop)
    (Gd : A → A → Prop) (h0 : S0 m Dn) (h1 : S1 Dn Gd) (h2 : S2 m Dn Gd) : Pstar m := by
  intro x y hx hy hn
  obtain ⟨f, hf⟩ := h0 x y hx hy hn
  obtain ⟨g, hg⟩ := h1 f x y hf
  exact ⟨g, h2 x y f g hx hy hf hg⟩

-- Dedicated fact/ground codes, disjoint from the two act codes.
-- Both ordered pairs of distinct acts receive facts and grounds.
def psrModel : Profile (Fin 6) where
  act := fun x => x = 0 ∨ x = 1
  diff := fun _ _ => False
  recv := fun _ _ => False

def dn (f x y : Fin 6) : Prop :=
  (f = 2 ∧ x = 0 ∧ y = 1) ∨ (f = 3 ∧ x = 1 ∧ y = 0)

def gd (g f : Fin 6) : Prop := (g = 4 ∧ f = 2) ∨ (g = 5 ∧ f = 3)

theorem psr_s0 : S0 psrModel dn := by
  intro x y hx hy hn
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (hn (hx.trans hy.symm)).elim
  · exact ⟨2, Or.inl ⟨rfl, hx, hy⟩⟩
  · exact ⟨3, Or.inr ⟨rfl, hx, hy⟩⟩
  · exact (hn (hx.trans hy.symm)).elim

theorem psr_s1 : S1 dn gd := by
  intro f x y hf
  rcases hf with hf | hf
  · exact ⟨4, Or.inl ⟨rfl, hf.1⟩⟩
  · exact ⟨5, Or.inr ⟨rfl, hf.1⟩⟩

theorem psr_pure_zero : PE psrModel 0 :=
  ⟨Or.inl rfl, fun ⟨_, h⟩ => h, fun ⟨_, h⟩ => h⟩

theorem psr_pure_one : PE psrModel 1 :=
  ⟨Or.inr rfl, fun ⟨_, h⟩ => h, fun ⟨_, h⟩ => h⟩

theorem psr_not_unique : ¬ Unique psrModel := by
  intro h
  exact (by decide : (0 : Fin 6) ≠ 1) (h 0 1 psr_pure_zero psr_pure_one)

theorem psr_not_pstar : ¬ Pstar psrModel :=
  fun h => psr_not_unique ((pstar_split psrModel).1 h).2

theorem psr_not_s2 : ¬ S2 psrModel dn gd :=
  fun h => psr_not_pstar (psr_with_bridge psrModel dn gd psr_s0 psr_s1 h)

theorem psr_countermodel : S0 psrModel dn ∧ S1 dn gd ∧ ¬ S2 psrModel dn gd ∧
    ¬ Pstar psrModel ∧ ¬ Unique psrModel :=
  ⟨psr_s0, psr_s1, psr_not_s2, psr_not_pstar, psr_not_unique⟩

-- A positive model: one pure act, the other two genuinely separated.
def positive : Profile (Fin 3) where
  act := fun _ => True
  diff := fun d x => d = x ∧ x ≠ 0
  recv := fun _ _ => False

theorem positive_pstar : Pstar positive := by
  intro x y _ _ hn
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun e => hn (hx.trans e.symm)
    exact ⟨y, Or.inl (Or.inr ⟨⟨rfl, hy⟩, fun h => hn h.1.symm⟩)⟩
  · exact ⟨x, Or.inl (Or.inl ⟨⟨rfl, hx⟩, fun h => hn h.1⟩)⟩

theorem positive_pure : PE positive 0 :=
  ⟨True.intro, fun ⟨_, h⟩ => h.2 rfl, fun ⟨_, h⟩ => h⟩

theorem positive_unique : Unique positive := ((pstar_split positive).1 positive_pstar).2

theorem relative_independence :
    (∃ (A : Type) (m : Profile A), PstarComp m ∧ (∃ x, PE m x) ∧ Unique m) ∧
    (∃ (A : Type) (m : Profile A), PstarComp m ∧ (∃ x, PE m x) ∧ ¬ Unique m) := by
  exact ⟨⟨Fin 3, positive, ((pstar_split positive).1 positive_pstar).1,
      ⟨0, positive_pure⟩, positive_unique⟩,
    ⟨Fin 4, four, four_comp, ⟨0, (four_pure 0).2 (Or.inl rfl)⟩, four_not_unique⟩⟩

-- Supposita and acts are separate sorts. A common act does not entail
-- identity of supposita without injectivity of the act assignment.
def actOf : Bool → Unit := fun _ => ()

theorem shared_act_distinct_supposita :
    (∀ s t : Bool, actOf s = actOf t) ∧ (∃ s t : Bool, s ≠ t ∧ actOf s = actOf t) :=
  ⟨fun _ _ => rfl, ⟨false, true, by decide, rfl⟩⟩

theorem act_identity_with_injectivity {S A : Type} (f : S → A)
    (h : Function.Injective f) : ∀ s t, f s = f t → s = t :=
  fun _ _ he => h he

-- Standalone finite, well-founded dependence graph with two roots.
def R (x y : Fin 3) : Prop := x ≠ 2 ∧ y = 2

def Root (x : Fin 3) : Prop := ¬ ∃ y, R y x

theorem finite_wf : WellFounded R := by
  constructor
  intro x
  apply Acc.intro
  intro y hy
  apply Acc.intro
  intro z hz
  exact (hy.1 hz.2).elim

theorem finite_irrefl : ∀ x, ¬ R x x := fun _ h => h.1 h.2

theorem finite_trans : ∀ x y z, R x y → R y z → R x z :=
  fun _ _ _ hxy hyz => (hyz.1 hxy.2).elim

theorem finite_root (x : Fin 3) : Root x ↔ x ≠ 2 := by
  constructor
  · intro h he
    exact h ⟨0, by decide, he⟩
  · intro h he
    obtain ⟨y, hy⟩ := he
    exact h hy.2

theorem finite_coverage : ∀ x, ∃ y, Root y ∧ (y = x ∨ R y x) := by
  intro x
  by_cases h : x = 2
  · exact ⟨0, (finite_root 0).2 (by decide), Or.inr ⟨by decide, h⟩⟩
  · exact ⟨x, (finite_root x).2 h, Or.inl rfl⟩

def rooted : Profile (Fin 3) where
  act := fun _ => True
  diff := fun _ x => x = 2
  recv := fun _ _ => False

theorem rooted_pe (x : Fin 3) : PE rooted x ↔ x ≠ 2 := by
  constructor
  · intro h he
    exact h.2.1 ⟨0, he⟩
  · intro h
    exact ⟨True.intro, fun ⟨_, hd⟩ => h hd, fun ⟨_, hr⟩ => hr⟩

theorem rooted_comp : PstarComp rooted := by
  classical
  intro x y _ _ hx hy hn
  have ex : x = 2 := by
    by_contra h
    exact hx ((rooted_pe x).2 h)
  have ey : y = 2 := by
    by_contra h
    exact hy ((rooted_pe y).2 h)
  exact (hn (ex.trans ey.symm)).elim

theorem rooted_not_unique : ¬ Unique rooted := by
  intro h
  exact (by decide : (0 : Fin 3) ≠ 1)
    (h 0 1 ((rooted_pe 0).2 (by decide)) ((rooted_pe 1).2 (by decide)))

theorem wellfounded_plurality : WellFounded R ∧ (∀ x, ¬ R x x) ∧
    (∀ x y z, R x y → R y z → R x z) ∧
    (∀ x, ∃ y, Root y ∧ (y = x ∨ R y x)) ∧
    (∀ x, PE rooted x ↔ Root x) ∧ (∃ x, PE rooted x) ∧
    PstarComp rooted ∧ ¬ Unique rooted :=
  ⟨finite_wf, finite_irrefl, finite_trans, finite_coverage,
    fun x => (rooted_pe x).trans (finite_root x).symm,
    ⟨0, (rooted_pe 0).2 (by decide)⟩, rooted_comp, rooted_not_unique⟩

end OIT.GeneralIndividuationAudit

/-!
Phase III: two comparative case-study specifications.
Aquinas, De ente et essentia IV: the existing general individuation
reconstructions are reused. Hegel, Science of Logic, Doctrine of Essence,
Ground: the second study tests an explicitly hypothetical relational
reading of reciprocal grounding versus progression, NOT a translation
of dialectical logic or a refutation of Hegel's philosophy.
Concrete baseline witnesses have fixed finite domains. General
conditional claims below are polymorphic in the object domain.
-/
namespace OIT.ComparativeMetaphysics

open OIT.UnifiedFramework (Baseline Cell Open)
open OIT.BaselineSensitivity (Support Restricted Minimal minimal_countermodels)
open OIT.GeneralIndividuationAudit

-- The Thomistic target and general bridge are evaluated on all
-- profile structures on this fixed four-element domain.
def positiveFour : Profile (Fin 4) where
  act := fun _ => True
  diff := fun d x => d = x ∧ x ≠ 0
  recv := fun _ _ => False

theorem positive_four_pure : PE positiveFour 0 :=
  ⟨True.intro, fun ⟨_, h⟩ => h.2 rfl, fun ⟨_, h⟩ => h⟩

theorem positive_four_general : Pstar positiveFour := by
  intro x y _ _ hn
  by_cases hx : x = 0
  · have hy : y ≠ 0 := fun e => hn (hx.trans e.symm)
    exact ⟨y, Or.inl (Or.inr ⟨⟨rfl, hy⟩, fun h => hn h.1.symm⟩)⟩
  · exact ⟨x, Or.inl (Or.inl ⟨⟨rfl, hx⟩, fun h => hn h.1⟩)⟩

def ThomasBase (m : Profile (Fin 4)) : Prop :=
  PstarComp m ∧ ∃ x, PE m x

theorem thomas_positive_base : ThomasBase positiveFour :=
  ⟨((pstar_split positiveFour).mp positive_four_general).1,
    ⟨0, positive_four_pure⟩⟩

theorem thomas_negative_base : ThomasBase four :=
  ⟨four_comp, ⟨0, (four_pure 0).mpr (Or.inl rfl)⟩⟩

def thomas : Baseline Unit Unit (Profile (Fin 4)) where
  admit := fun _ => True
  evidence := fun _ _ => True
  active := fun _ => True
  models := fun _ => ThomasBase
  live := fun _ _ => ⟨positiveFour, thomas_positive_base⟩

def thomasBridge (_ : Unit) (m : Profile (Fin 4)) : Prop := Pstar m
def thomasTarget (m : Profile (Fin 4)) : Prop := Unique m

theorem thomas_cell (m : Profile (Fin 4)) :
    Cell thomas () m ↔ ThomasBase m := by
  constructor
  · rintro ⟨_, _, _, h⟩
    exact h
  · intro h
    exact ⟨(), True.intro, fun _ _ => Iff.rfl, h⟩

theorem thomas_open : Open thomas () thomasTarget :=
  ⟨True.intro,
    ⟨positiveFour, (thomas_cell _).mpr thomas_positive_base,
      ((pstar_split positiveFour).mp positive_four_general).2⟩,
    ⟨four, (thomas_cell _).mpr thomas_negative_base, four_not_unique⟩⟩

theorem thomas_bridge_support :
    Support thomas () thomasBridge {()} thomasTarget := by
  refine ⟨True.intro, ⟨positiveFour, (thomas_cell _).mpr thomas_positive_base, ?_⟩, ?_⟩
  · intro _ _
    exact positive_four_general
  · intro m h
    exact ((pstar_split m).mp (h.2 () (by decide))).2

theorem thomas_bridge_exact {A : Type} (m : Profile A) (h : PstarComp m) :
    Pstar m ↔ Unique m :=
  ⟨fun hp => ((pstar_split m).mp hp).2,
    fun hu => (pstar_split m).mpr ⟨h, hu⟩⟩

theorem thomas_empty_not_support :
    ¬ Support thomas () thomasBridge ∅ thomasTarget := by
  intro h
  exact four_not_unique (h.2.2 four
    ((OIT.BaselineSensitivity.empty_restriction thomas () thomasBridge four).mpr
      ((thomas_cell four).mpr thomas_negative_base)))

theorem thomas_minimal :
    Minimal thomas () thomasBridge {()} thomasTarget := by
  classical
  refine ⟨thomas_bridge_support, ?_⟩
  intro t ht hs
  have hc := Finset.card_lt_card ht
  have hz : t.card = 0 := by simpa using hc
  have he := Finset.card_eq_zero.mp hz
  subst t
  exact thomas_empty_not_support hs

-- Hegel-inspired interpretation audit. Step and Ground are DISTINCT
-- relations. Identifying developmental order with ontological ground
-- in either direction is a declared bridge, not a historical premise.
def Forward {A : Type} (S G : A → A → Prop) : Prop :=
  ∀ x y, S x y → G x y
def Backward {A : Type} (S G : A → A → Prop) : Prop :=
  ∀ x y, S x y → G y x
def Reciprocal {A : Type} (G : A → A → Prop) : Prop :=
  ∃ x y, x ≠ y ∧ G x y ∧ G y x
def Asymmetric {A : Type} (G : A → A → Prop) : Prop :=
  ∀ x y, G x y → ¬ G y x

theorem two_bridges_force_reciprocity {A : Type} (S G : A → A → Prop)
    (hs : ∃ x y, x ≠ y ∧ S x y)
    (hf : Forward S G) (hb : Backward S G) : Reciprocal G := by
  obtain ⟨x, y, hne, hxy⟩ := hs
  exact ⟨x, y, hne, hf x y hxy, hb x y hxy⟩

theorem asymmetry_blocks_reciprocity {A : Type} (G : A → A → Prop)
    (ha : Asymmetric G) : ¬ Reciprocal G := by
  rintro ⟨x, y, _, h, k⟩
  exact ha x y h k

theorem interpretation_incompatibility {A : Type} (S G : A → A → Prop)
    (hs : ∃ x y, x ≠ y ∧ S x y)
    (hf : Forward S G) (hb : Backward S G) (ha : Asymmetric G) : False :=
  asymmetry_blocks_reciprocity G ha (two_bridges_force_reciprocity S G hs hf hb)

def step (x y : Bool) : Prop := x = false ∧ y = true
def reverseStep (x y : Bool) : Prop := step y x
def cycle (x y : Bool) : Prop := step x y ∨ step y x

theorem step_witness : ∃ x y, x ≠ y ∧ step x y :=
  ⟨false, true, by decide, rfl, rfl⟩

theorem step_asymmetric : Asymmetric step := by
  intro x y h k
  exact (by decide : (false : Bool) ≠ true) (h.1.symm.trans k.2)

theorem reverse_asymmetric : Asymmetric reverseStep := by
  intro x y h k
  exact step_asymmetric y x h k

theorem cycle_forward : Forward step cycle := fun _ _ h => Or.inl h
theorem cycle_backward : Backward step cycle := fun _ _ h => Or.inr h

def hegel (strict : Bool) : Baseline Unit Unit (Bool → Bool → Prop) where
  admit := fun _ => True
  evidence := fun _ _ => True
  active := fun _ => True
  models := fun _ G => strict = false ∨ Asymmetric G
  live := fun _ _ => ⟨step, Or.inr step_asymmetric⟩

def hegelBridge (a : Bool) (G : Bool → Bool → Prop) : Prop :=
  if a then Forward step G else Backward step G

def hegelTarget (G : Bool → Bool → Prop) : Prop := Reciprocal G

theorem hegel_cell (strict : Bool) (G : Bool → Bool → Prop) :
    Cell (hegel strict) () G ↔ strict = false ∨ Asymmetric G := by
  constructor
  · rintro ⟨_, _, _, h⟩
    exact h
  · intro h
    exact ⟨(), True.intro, fun _ _ => Iff.rfl, h⟩

theorem hegel_open : Open (hegel false) () hegelTarget :=
  ⟨True.intro,
    ⟨cycle, (hegel_cell false _).mpr (Or.inl rfl),
      two_bridges_force_reciprocity step cycle step_witness cycle_forward cycle_backward⟩,
    ⟨step, (hegel_cell false _).mpr (Or.inl rfl),
      asymmetry_blocks_reciprocity step step_asymmetric⟩⟩

theorem hegel_joint_support :
    Support (hegel false) () hegelBridge {true, false} hegelTarget := by
  refine ⟨True.intro, ⟨cycle, (hegel_cell false _).mpr (Or.inl rfl), ?_⟩, ?_⟩
  · intro a _
    cases a
    · exact cycle_backward
    · exact cycle_forward
  · intro G h
    exact two_bridges_force_reciprocity step G step_witness
      (h.2 true (by decide)) (h.2 false (by decide))

theorem hegel_forward_not_enough :
    ¬ Support (hegel false) () hegelBridge {true} hegelTarget := by
  intro h
  have hw : Restricted (hegel false) () hegelBridge {true} step := by
    refine ⟨(hegel_cell false _).mpr (Or.inl rfl), ?_⟩
    intro a ha
    have he := Finset.mem_singleton.mp ha
    subst a
    exact fun _ _ h => h
  exact asymmetry_blocks_reciprocity step step_asymmetric (h.2.2 _ hw)

theorem hegel_backward_not_enough :
    ¬ Support (hegel false) () hegelBridge {false} hegelTarget := by
  intro h
  have hw : Restricted (hegel false) () hegelBridge {false} reverseStep := by
    refine ⟨(hegel_cell false _).mpr (Or.inl rfl), ?_⟩
    intro a ha
    have he := Finset.mem_singleton.mp ha
    subst a
    exact fun _ _ h => h
  exact asymmetry_blocks_reciprocity reverseStep reverse_asymmetric (h.2.2 _ hw)

theorem hegel_strict_negative :
    OIT.UnifiedFramework.Positive (hegel true) () (fun G => ¬ hegelTarget G) := by
  refine ⟨True.intro, ?_⟩
  intro G h
  rcases (hegel_cell true G).mp h with h | h
  · exact False.elim ((by decide : (true : Bool) ≠ false) h)
  · exact asymmetry_blocks_reciprocity G h

theorem hegel_strict_joint_inconsistent :
    ¬ ∃ G, Restricted (hegel true) () hegelBridge {true, false} G := by
  rintro ⟨G, h⟩
  have hp := two_bridges_force_reciprocity step G step_witness
    (h.2 true (by decide)) (h.2 false (by decide))
  exact hegel_strict_negative.2 G h.1 hp

theorem hegel_strict_not_support :
    ¬ Support (hegel true) () hegelBridge {true, false} hegelTarget :=
  fun h => hegel_strict_joint_inconsistent h.2.1

-- Comparative signature: a general individuation bridge decides the
-- Thomistic proxy; the two Hegel-inspired bridges jointly decide the
-- reciprocal-ground proxy but become inconsistent on a strict base.
theorem comparative_signature :
    Open thomas () thomasTarget ∧
    Minimal thomas () thomasBridge {()} thomasTarget ∧
    Open (hegel false) () hegelTarget ∧
    Support (hegel false) () hegelBridge {true, false} hegelTarget ∧
    ¬ Support (hegel false) () hegelBridge {true} hegelTarget ∧
    ¬ Support (hegel false) () hegelBridge {false} hegelTarget ∧
    ¬ Support (hegel true) () hegelBridge {true, false} hegelTarget :=
  ⟨thomas_open, thomas_minimal, hegel_open, hegel_joint_support,
    hegel_forward_not_enough, hegel_backward_not_enough, hegel_strict_not_support⟩

end OIT.ComparativeMetaphysics






/-!
Phase IV: controlled comparison with a fixed-reconstruction consequence report.
This is NOT an implementation or impossibility theorem for Computational
Hermeneutics (CH). CH can enrich its inputs and reproduce the OIT report.
We isolate the exact information lost when a report factors only through
the individually admitted model classes and the target.
The Thomistic proxy is inherited, not a new historical reconstruction.
-/
namespace OIT.ComputationalHermeneuticsComparison

open OIT.UnifiedFramework
open OIT.GeneralIndividuationAudit
open OIT.ComparativeMetaphysics

abbrev World := Profile (Fin 4)

-- false = thin reconstruction; true = thick reconstruction.
def Reconstruction (c : Bool) (m : World) : Prop :=
  ThomasBase m ∧ (c = true → Pstar m)

def Target (m : World) : Prop := Unique m

theorem common_positive (c : Bool) : Reconstruction c positiveFour :=
  ⟨thomas_positive_base, fun _ => positive_four_general⟩

theorem thin_negative : Reconstruction false four :=
  ⟨thomas_negative_base, fun h => False.elim ((by decide : (false : Bool) ≠ true) h)⟩

theorem positive_target : Target positiveFour :=
  ((pstar_split positiveFour).mp positive_four_general).2

theorem negative_target : ¬ Target four := four_not_unique

theorem thick_entails (m : World) (h : Reconstruction true m) : Target m :=
  ((pstar_split m).mp (h.2 rfl)).2

-- Only the availability of the distinguishing observation changes.
def audit (fine : Bool) : Baseline Bool Unit World where
  admit := fun _ => True
  evidence := fun _ c => c = true
  active := fun _ => fine = true
  models := Reconstruction
  live := fun c _ => ⟨positiveFour, common_positive c⟩

theorem same_admission (c : Bool) :
    (audit false).admit c ↔ (audit true).admit c := Iff.rfl

theorem same_models (c : Bool) (m : World) :
    (audit false).models c m ↔ (audit true).models c m := Iff.rfl

theorem coarse_cell_exact (c : Bool) (m : World) :
    Cell (audit false) c m ↔ ThomasBase m := by
  constructor
  · rintro ⟨d, _, _, hm⟩
    exact hm.1
  · intro hm
    refine ⟨false, True.intro, ?_, ⟨hm, ?_⟩⟩
    · intro i hi
      exact False.elim ((by decide : (false : Bool) ≠ true) hi)
    · intro h
      exact False.elim ((by decide : (false : Bool) ≠ true) h)

theorem fine_cell_exact (c : Bool) (m : World) :
    Cell (audit true) c m ↔ Reconstruction c m := by
  constructor
  · rintro ⟨d, _, he, hm⟩
    have h := he () rfl
    change (c = true ↔ d = true) at h
    have hd : c = d := by
      cases c <;> cases d <;> simp_all
    cases hd
    exact hm
  · intro hm
    exact own_model_in_cell (audit true) c m True.intro hm

-- A conventional fixed-reconstruction report: two-sided consequence.
def DirectPositive (b : Baseline Bool Unit World) (c : Bool) (q : World → Prop) : Prop :=
  ∀ m, b.models c m → q m

theorem direct_invariant (c : Bool) (q : World → Prop) :
    DirectPositive (audit false) c q ↔ DirectPositive (audit true) c q := Iff.rfl

theorem direct_thin_open (fine : Bool) :
    ¬ DirectPositive (audit fine) false Target ∧
    ¬ DirectPositive (audit fine) false (fun m => ¬ Target m) :=
  ⟨fun h => negative_target (h four thin_negative),
    fun h => h positiveFour (common_positive false) positive_target⟩

theorem direct_thick_positive (fine : Bool) :
    DirectPositive (audit fine) true Target := thick_entails

theorem coarse_all_open (c : Bool) : Open (audit false) c Target :=
  ⟨True.intro,
    ⟨positiveFour, (coarse_cell_exact c _).mpr thomas_positive_base, positive_target⟩,
    ⟨four, (coarse_cell_exact c _).mpr thomas_negative_base, negative_target⟩⟩

theorem coarse_bilateral :
    ¬ Possible (audit false) Target ∧
    ¬ Possible (audit false) (fun m => ¬ Target m) :=
  (bilateral_exact (audit false) Target).mpr (fun c _ => coarse_all_open c)

theorem fine_thin_open : Open (audit true) false Target :=
  ⟨True.intro,
    ⟨positiveFour, (fine_cell_exact false _).mpr (common_positive false), positive_target⟩,
    ⟨four, (fine_cell_exact false _).mpr thin_negative, negative_target⟩⟩

theorem fine_thick_positive : Positive (audit true) true Target :=
  ⟨True.intro, fun m hm => thick_entails m ((fine_cell_exact true m).mp hm)⟩

theorem fine_possible : Possible (audit true) Target :=
  ⟨true, fine_thick_positive⟩

theorem fine_no_negative : ¬ Possible (audit true) (fun m => ¬ Target m) := by
  rintro ⟨c, _, h⟩
  exact h positiveFour
    (own_model_in_cell (audit true) c positiveFour True.intro (common_positive c))
    positive_target

theorem neither_robust (fine : Bool) :
    ¬ Robust (audit fine) Target ∧
    ¬ Robust (audit fine) (fun m => ¬ Target m) := by
  constructor
  · intro h
    exact negative_target ((h.2 false True.intro).2 four
      (own_model_in_cell (audit fine) false four True.intro thin_negative))
  · intro h
    exact (h.2 false True.intro).2 positiveFour
      (own_model_in_cell (audit fine) false positiveFour True.intro (common_positive false))
      positive_target

theorem robust_unchanged (q : World → Prop) :
    Robust (audit false) q ↔ Robust (audit true) q :=
  robust_partition_invariant _ _ q same_admission same_models

-- Stronger than the invariance of the yes/no consequence table:
-- any report whose ONLY inputs are admission, full individual model
-- classes and target cannot recover partition-sensitive possibility.
def FixedInputReport (r : (Bool → Prop) → (Bool → World → Prop) →
    (World → Prop) → Prop) (b : Baseline Bool Unit World) : Prop :=
  r b.admit b.models Target

theorem no_fixed_input_report
    (r : (Bool → Prop) → (Bool → World → Prop) → (World → Prop) → Prop) :
    ¬ (∀ fine : Bool, FixedInputReport r (audit fine) ↔ Possible (audit fine) Target) := by
  intro h
  have hf := (h true).mpr fine_possible
  have hc : FixedInputReport r (audit false) := hf
  exact coarse_bilateral.1 ((h false).mp hc)

-- Positive control: a report given the observation relation as well
-- can reproduce possibility exactly. No claim of exclusive capability.
def EnrichedReport (b : Baseline Bool Unit World) : Prop :=
  ∃ c, b.admit c ∧ ∀ d, b.admit d →
    OIT.CentralMetaTheorem.Agree b.evidence b.active c d →
      ∀ m, b.models d m → Target m

theorem enriched_report_exact (b : Baseline Bool Unit World) :
    EnrichedReport b ↔ Possible b Target := by
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, ?_⟩
    rintro m ⟨d, hd, he, hm⟩
    exact h d hd he m hm
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, fun d hd he m hm => h m ⟨d, hd, he, hm⟩⟩

theorem comparative_result :
    (∀ c q, DirectPositive (audit false) c q ↔ DirectPositive (audit true) c q) ∧
    (∀ q, Robust (audit false) q ↔ Robust (audit true) q) ∧
    ¬ Possible (audit false) Target ∧ Possible (audit true) Target :=
  ⟨direct_invariant, robust_unchanged, coarse_bilateral.1, fine_possible⟩

end OIT.ComputationalHermeneuticsComparison



/-!
Phase V: observation selection as a relative hitting-set problem.
Criterion admission and model classes are fixed throughout.
An observation distinguishes criteria; it is NOT an additional premise
on worlds, nor a proof of the observation's epistemic warrant.
Minimality is relative to a declared observation library and center.
No general effective test for first-order countermodel existence is assumed.
-/
namespace OIT.ObservationSelection

open OIT.UnifiedFramework
open OIT.CentralMetaTheorem (Agree)

variable {C I W : Type}

def withObs (b : Baseline C I W) (s : Finset I) : Baseline C I W where
  admit := b.admit
  evidence := b.evidence
  active := fun i => i ∈ s
  models := b.models
  live := b.live

-- A bad criterion has a genuine countermodel to the target.
def Bad (b : Baseline C I W) (q : W → Prop) (d : C) : Prop :=
  b.admit d ∧ ∃ w, b.models d w ∧ ¬ q w

def Distinguishes (b : Baseline C I W) (i : I) (c d : C) : Prop :=
  ¬ (b.evidence i c ↔ b.evidence i d)

def Hits (b : Baseline C I W) (c : C) (q : W → Prop) (s : Finset I) : Prop :=
  ∀ d, Bad b q d → ∃ i, i ∈ s ∧ Distinguishes b i c d

theorem positive_iff_hits (b : Baseline C I W) (c : C) (q : W → Prop)
    (s : Finset I) :
    Positive (withObs b s) c q ↔ b.admit c ∧ Hits b c q s := by
  classical
  constructor
  · intro hp
    refine ⟨hp.1, ?_⟩
    intro d hd
    obtain ⟨ha, w, hw, hn⟩ := hd
    by_contra h
    have he : Agree (withObs b s).evidence (withObs b s).active c d := by
      intro i hi
      by_contra hne
      exact h ⟨i, hi, hne⟩
    exact hn (hp.2 w ⟨d, ha, he, hw⟩)
  · rintro ⟨hc, hh⟩
    refine ⟨hc, ?_⟩
    rintro w ⟨d, hd, he, hw⟩
    by_contra hn
    obtain ⟨i, hi, hne⟩ := hh d ⟨hd, w, hw, hn⟩
    exact hne (he i hi)

theorem possible_iff_hits (b : Baseline C I W) (q : W → Prop) (s : Finset I) :
    Possible (withObs b s) q ↔ ∃ c, b.admit c ∧ Hits b c q s := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, (positive_iff_hits b c q s).mp hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, (positive_iff_hits b c q s).mpr hc⟩

theorem bad_center_never_positive (b : Baseline C I W) (c : C) (q : W → Prop)
    (s : Finset I) (h : Bad b q c) : ¬ Positive (withObs b s) c q := by
  intro hp
  obtain ⟨i, _, hi⟩ := ((positive_iff_hits b c q s).mp hp).2 c h
  exact hi Iff.rfl

theorem hits_mono (b : Baseline C I W) (c : C) (q : W → Prop)
    (s t : Finset I) (hst : s ⊆ t) (h : Hits b c q s) : Hits b c q t := by
  intro d hd
  obtain ⟨i, hi, hs⟩ := h d hd
  exact ⟨i, hst hi, hs⟩

theorem positive_mono (b : Baseline C I W) (c : C) (q : W → Prop)
    (s t : Finset I) (hst : s ⊆ t) (h : Positive (withObs b s) c q) :
    Positive (withObs b t) c q := by
  obtain ⟨hc, hh⟩ := (positive_iff_hits b c q s).mp h
  exact (positive_iff_hits b c q t).mpr ⟨hc, hits_mono b c q s t hst hh⟩

theorem possible_mono (b : Baseline C I W) (q : W → Prop)
    (s t : Finset I) (hst : s ⊆ t) (h : Possible (withObs b s) q) :
    Possible (withObs b t) q := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, positive_mono b c q s t hst hc⟩

theorem robust_invariant (b : Baseline C I W) (q : W → Prop) (s t : Finset I) :
    Robust (withObs b s) q ↔ Robust (withObs b t) q :=
  robust_partition_invariant _ _ q (fun _ => Iff.rfl) (fun _ _ => Iff.rfl)

theorem no_obs_exact (b : Baseline C I W) (c : C) (q : W → Prop) :
    Positive (withObs b ∅) c q ↔ b.admit c ∧ ∀ d, ¬ Bad b q d := by
  rw [positive_iff_hits]
  constructor
  · rintro ⟨hc, hh⟩
    refine ⟨hc, ?_⟩
    intro d hd
    obtain ⟨i, hi, _⟩ := hh d hd
    simp at hi
  · rintro ⟨hc, hn⟩
    exact ⟨hc, fun d hd => False.elim (hn d hd)⟩

-- A bad criterion indistinguishable under the ENTIRE declared pool
-- prevents all subpackages of that pool from licensing the center.
theorem unresolved_obstruction (b : Baseline C I W) (c d : C) (q : W → Prop)
    (pool s : Finset I) (hs : s ⊆ pool) (hd : Bad b q d)
    (he : ∀ i, i ∈ pool → (b.evidence i c ↔ b.evidence i d)) :
    ¬ Positive (withObs b s) c q := by
  intro hp
  obtain ⟨i, hi, hn⟩ := ((positive_iff_hits b c q s).mp hp).2 d hd
  exact hn (he i (hs hi))

theorem pool_feasibility (b : Baseline C I W) (c : C) (q : W → Prop)
    (pool : Finset I) :
    (∃ s : Finset I, s ⊆ pool ∧ Positive (withObs b s) c q) ↔
      b.admit c ∧ Hits b c q pool := by
  constructor
  · rintro ⟨s, hs, hp⟩
    exact (positive_iff_hits b c q pool).mp (positive_mono b c q s pool hs hp)
  · intro h
    exact ⟨pool, fun _ hi => hi, (positive_iff_hits b c q pool).mpr h⟩

def MinimalObs (b : Baseline C I W) (c : C) (q : W → Prop) (s : Finset I) : Prop :=
  Positive (withObs b s) c q ∧
    ∀ t : Finset I, t ⊂ s → ¬ Positive (withObs b t) c q

theorem minimal_exists (b : Baseline C I W) (c : C) (q : W → Prop)
    (pool : Finset I) (h : Positive (withObs b pool) c q) :
    ∃ s : Finset I, s ⊆ pool ∧ MinimalObs b c q s := by
  obtain ⟨s, hs, hp, hm⟩ := OIT.BaselineSensitivity.finite_minimal
    (fun t => Positive (withObs b t) c q) pool h
  exact ⟨s, hs, hp, hm⟩

-- Every observation in a minimal package has a private bad criterion:
-- it distinguishes that criterion and no other selected observation does.
def PrivateWitness (b : Baseline C I W) (c : C) (q : W → Prop)
    (s : Finset I) (i : I) : Prop :=
  ∃ d, Bad b q d ∧ Distinguishes b i c d ∧
    ∀ j, j ∈ s → j ≠ i → (b.evidence j c ↔ b.evidence j d)

theorem minimal_private_exact [DecidableEq I] (b : Baseline C I W)
    (c : C) (q : W → Prop) (s : Finset I) :
    MinimalObs b c q s ↔
      Positive (withObs b s) c q ∧ ∀ i, i ∈ s → PrivateWitness b c q s i := by
  classical
  constructor
  · rintro ⟨hp, hm⟩
    refine ⟨hp, ?_⟩
    intro i hi
    have hn := hm (s.erase i) (Finset.erase_ssubset hi)
    have hnot : ¬ Hits b c q (s.erase i) :=
      fun hh => hn ((positive_iff_hits b c q _).mpr ⟨hp.1, hh⟩)
    have hex : ∃ d, Bad b q d ∧
        ∀ j, j ∈ s.erase i → (b.evidence j c ↔ b.evidence j d) := by
      by_contra he
      apply hnot
      intro d hd
      by_contra hh
      apply he
      refine ⟨d, hd, ?_⟩
      intro j hj
      by_contra hne
      exact hh ⟨j, hj, hne⟩
    obtain ⟨d, hd, he⟩ := hex
    refine ⟨d, hd, ?_, ?_⟩
    · obtain ⟨j, hj, hs⟩ := ((positive_iff_hits b c q s).mp hp).2 d hd
      by_cases hji : j = i
      · subst j
        exact hs
      · exact False.elim (hs (he j (Finset.mem_erase.mpr ⟨hji, hj⟩)))
    · intro j hj hji
      exact he j (Finset.mem_erase.mpr ⟨hji, hj⟩)
  · rintro ⟨hp, hw⟩
    refine ⟨hp, ?_⟩
    intro t ht hpt
    have hex : ∃ i, i ∈ s ∧ i ∉ t := by
      by_contra hn
      have hst : s ⊆ t := by
        intro i hi
        by_contra hni
        exact hn ⟨i, hi, hni⟩
      exact (not_lt_of_ge (Finset.card_le_card hst)) (Finset.card_lt_card ht)
    obtain ⟨i, hi, hni⟩ := hex
    obtain ⟨d, hd, _, he⟩ := hw i hi
    obtain ⟨j, hj, hn⟩ := ((positive_iff_hits b c q t).mp hpt).2 d hd
    exact hn (he j (ht.subset hj) (fun h => hni (h ▸ hj)))

-- A finite, text-independent observation-library example over the
-- previously checked Thomistic proxy. Observations are stipulated
-- tests of criterion identity, not historical evidence about Aquinas.
namespace Example

open OIT.GeneralIndividuationAudit
open OIT.ComparativeMetaphysics

abbrev ObsWorld : Type := Profile (Fin 4)

def recon (c : Fin 3) (m : ObsWorld) : Prop :=
  ThomasBase m ∧ (c = 0 → Pstar m)

def target (m : ObsWorld) : Prop := Unique m

def baseline : Baseline (Fin 3) (Fin 3) ObsWorld where
  admit := fun _ => True
  evidence := fun i c => c = i
  active := fun _ => True
  models := recon
  live := fun _ _ => ⟨positiveFour, thomas_positive_base, fun _ => positive_four_general⟩

theorem bad_exact (d : Fin 3) : Bad baseline target d ↔ d ≠ 0 := by
  constructor
  · rintro ⟨_, m, hm, hn⟩ h
    exact hn ((pstar_split m).mp (hm.2 h)).2
  · intro h
    exact ⟨True.intro, four, ⟨thomas_negative_base, fun h0 => False.elim (h h0)⟩,
      four_not_unique⟩

theorem distinguishes_exact (i d : Fin 3) (hd : d ≠ 0) :
    Distinguishes baseline i 0 d ↔ i = 0 ∨ i = d := by
  change (¬ ((0 : Fin 3) = i ↔ d = i)) ↔ i = 0 ∨ i = d
  constructor
  · intro h
    by_contra hn
    apply h
    constructor
    · intro he
      exact False.elim (hn (Or.inl he.symm))
    · intro he
      exact False.elim (hn (Or.inr he.symm))
  · rintro (h | h)
    · subst i
      exact fun he => hd (he.mp rfl)
    · subst i
      exact fun he => hd (he.mpr rfl).symm

theorem center_exact (s : Finset (Fin 3)) :
    Positive (withObs baseline s) 0 target ↔
      (0 : Fin 3) ∈ s ∨ ((1 : Fin 3) ∈ s ∧ (2 : Fin 3) ∈ s) := by
  classical
  constructor
  · intro hp
    by_cases h0 : (0 : Fin 3) ∈ s
    · exact Or.inl h0
    · apply Or.inr
      have hh := ((positive_iff_hits baseline 0 target s).mp hp).2
      have one : (1 : Fin 3) ≠ 0 := by decide
      have two : (2 : Fin 3) ≠ 0 := by decide
      obtain ⟨i, hi, he⟩ := hh 1 ((bad_exact 1).mpr one)
      obtain ⟨j, hj, hf⟩ := hh 2 ((bad_exact 2).mpr two)
      rcases (distinguishes_exact i 1 one).mp he with h | h
      · exact False.elim (h0 (h ▸ hi))
      · rcases (distinguishes_exact j 2 two).mp hf with k | k
        · exact False.elim (h0 (k ▸ hj))
        · exact ⟨h ▸ hi, k ▸ hj⟩
  · intro h
    refine (positive_iff_hits baseline 0 target s).mpr ⟨True.intro, ?_⟩
    intro d hd
    have hn := (bad_exact d).mp hd
    rcases h with h0 | ⟨h1, h2⟩
    · exact ⟨0, h0, (distinguishes_exact 0 d hn).mpr (Or.inl rfl)⟩
    · have hall : d = 0 ∨ d = 1 ∨ d = 2 := by
        fin_cases d <;> decide
      rcases hall with h | h | h
      · exact False.elim (hn h)
      · subst d
        exact ⟨1, h1, (distinguishes_exact 1 1 hn).mpr (Or.inr rfl)⟩
      · subst d
        exact ⟨2, h2, (distinguishes_exact 2 2 hn).mpr (Or.inr rfl)⟩

theorem possible_exact (s : Finset (Fin 3)) :
    Possible (withObs baseline s) target ↔
      (0 : Fin 3) ∈ s ∨ ((1 : Fin 3) ∈ s ∧ (2 : Fin 3) ∈ s) := by
  constructor
  · rintro ⟨c, hc⟩
    by_cases h : c = 0
    · subst c
      exact (center_exact s).mp hc
    · exact False.elim (bad_center_never_positive baseline c target s ((bad_exact c).mpr h) hc)
  · intro h
    exact ⟨0, (center_exact s).mpr h⟩

theorem singleton_minimal :
    MinimalObs baseline 0 target ({0} : Finset (Fin 3)) := by
  refine (minimal_private_exact baseline 0 target _).mpr ⟨?_, ?_⟩
  · exact (center_exact _).mpr (Or.inl (by decide))
  · intro i hi
    have h := Finset.mem_singleton.mp hi
    subst i
    refine ⟨1, (bad_exact 1).mpr (by decide),
      (distinguishes_exact 0 1 (by decide)).mpr (Or.inl rfl), ?_⟩
    intro j hj hn
    exact False.elim (hn (Finset.mem_singleton.mp hj))

theorem pair_minimal :
    MinimalObs baseline 0 target ({1, 2} : Finset (Fin 3)) := by
  refine (minimal_private_exact baseline 0 target _).mpr ⟨?_, ?_⟩
  · exact (center_exact _).mpr (Or.inr ⟨by decide, by decide⟩)
  · intro i hi
    have hi0 : i ≠ 0 := by
      intro h
      subst i
      exact (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))) hi
    refine ⟨i, (bad_exact i).mpr hi0,
      (distinguishes_exact i i hi0).mpr (Or.inr rfl), ?_⟩
    intro j hj hji
    have hj0 : j ≠ 0 := by
      intro h
      subst j
      exact (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))) hj
    change ((0 : Fin 3) = j ↔ i = j)
    exact ⟨fun h => False.elim (hj0 h.symm), fun h => False.elim (hji h.symm)⟩

theorem different_cardinalities :
    MinimalObs baseline 0 target ({0} : Finset (Fin 3)) ∧
    MinimalObs baseline 0 target ({1, 2} : Finset (Fin 3)) ∧
    ({0} : Finset (Fin 3)).card < ({1, 2} : Finset (Fin 3)).card :=
  ⟨singleton_minimal, pair_minimal, by decide⟩

end Example
end OIT.ObservationSelection

#print axioms OIT.ObservationSelection.positive_iff_hits
#print axioms OIT.ObservationSelection.possible_iff_hits
#print axioms OIT.ObservationSelection.bad_center_never_positive
#print axioms OIT.ObservationSelection.hits_mono
#print axioms OIT.ObservationSelection.positive_mono
#print axioms OIT.ObservationSelection.possible_mono
#print axioms OIT.ObservationSelection.robust_invariant
#print axioms OIT.ObservationSelection.no_obs_exact
#print axioms OIT.ObservationSelection.unresolved_obstruction
#print axioms OIT.ObservationSelection.pool_feasibility
#print axioms OIT.ObservationSelection.minimal_exists
#print axioms OIT.ObservationSelection.minimal_private_exact
#print axioms OIT.ObservationSelection.Example.bad_exact
#print axioms OIT.ObservationSelection.Example.distinguishes_exact
#print axioms OIT.ObservationSelection.Example.center_exact
#print axioms OIT.ObservationSelection.Example.possible_exact
#print axioms OIT.ObservationSelection.Example.singleton_minimal
#print axioms OIT.ObservationSelection.Example.pair_minimal
#print axioms OIT.ObservationSelection.Example.different_cardinalities
#eval Lean.versionString

/-!
Phase VI: finite observation optimization across baseline families.
All claims are relative to a declared pool, fixed center and target.
Uniform local positive licensing is not the global Robust predicate.
Existence is classical and does not imply effective countermodel search.
-/
namespace OIT.ObservationOptimization

open OIT.UnifiedFramework
open OIT.ObservationSelection

variable {C I W K : Type}

def Optimal (P : Finset I → Prop) (pool s : Finset I) : Prop :=
  s ⊆ pool ∧ P s ∧ ∀ t : Finset I, t ⊆ pool → P t → s.card ≤ t.card

theorem optimal_exists (P : Finset I → Prop) (pool : Finset I)
    (h : ∃ s : Finset I, s ⊆ pool ∧ P s) :
    ∃ s : Finset I, Optimal P pool s := by
  classical
  have hex : ∃ n : Nat, ∃ s : Finset I, s ⊆ pool ∧ P s ∧ s.card = n := by
    obtain ⟨s, hs, hp⟩ := h
    exact ⟨s.card, s, hs, hp, rfl⟩
  obtain ⟨s, hs, hp, hc⟩ := Nat.find_spec hex
  refine ⟨s, hs, hp, ?_⟩
  intro t ht hpt
  rw [hc]
  exact Nat.find_min' hex ⟨t, ht, hpt, rfl⟩

theorem optimal_is_minimal (P : Finset I → Prop) (pool s : Finset I)
    (h : Optimal P pool s) :
    P s ∧ ∀ t : Finset I, t ⊂ s → ¬ P t := by
  refine ⟨h.2.1, ?_⟩
  intro t ht hp
  have hle := h.2.2 t (fun i hi => h.1 (ht.subset hi)) hp
  exact (not_lt_of_ge hle) (Finset.card_lt_card ht)

theorem optimal_obs_exists (b : Baseline C I W) (c : C) (q : W → Prop)
    (pool : Finset I) (hp : Positive (withObs b pool) c q) :
    ∃ s : Finset I, Optimal (fun t => Positive (withObs b t) c q) pool s :=
  optimal_exists _ pool ⟨pool, fun _ hi => hi, hp⟩

theorem optimal_obs_minimal (b : Baseline C I W) (c : C) (q : W → Prop)
    (pool s : Finset I) (h : Optimal (fun t => Positive (withObs b t) c q) pool s) :
    MinimalObs b c q s :=
  optimal_is_minimal _ pool s h

-- Each baseline may vary admission, evidence and reconstruction.
-- The same observation set and the same center must work in all.
def UniformPositive (f : K → Baseline C I W) (c : C) (q : W → Prop)
    (s : Finset I) : Prop :=
  ∀ k, Positive (withObs (f k) s) c q

theorem uniform_hits_exact (f : K → Baseline C I W) (c : C) (q : W → Prop)
    (s : Finset I) :
    UniformPositive f c q s ↔ ∀ k, (f k).admit c ∧ Hits (f k) c q s := by
  constructor
  · intro h k
    exact (positive_iff_hits (f k) c q s).mp (h k)
  · intro h k
    exact (positive_iff_hits (f k) c q s).mpr (h k)

theorem uniform_mono (f : K → Baseline C I W) (c : C) (q : W → Prop)
    (s t : Finset I) (hst : s ⊆ t) (h : UniformPositive f c q s) :
    UniformPositive f c q t :=
  fun k => positive_mono (f k) c q s t hst (h k)

theorem uniform_feasibility (f : K → Baseline C I W) (c : C) (q : W → Prop)
    (pool : Finset I) :
    (∃ s : Finset I, s ⊆ pool ∧ UniformPositive f c q s) ↔
      ∀ k, ∃ s : Finset I, s ⊆ pool ∧ Positive (withObs (f k) s) c q := by
  constructor
  · rintro ⟨s, hs, hp⟩ k
    exact ⟨s, hs, hp k⟩
  · intro h
    refine ⟨pool, fun _ hi => hi, ?_⟩
    intro k
    obtain ⟨s, hs, hp⟩ := h k
    exact positive_mono (f k) c q s pool hs hp

theorem uniform_optimal_exists (f : K → Baseline C I W) (c : C) (q : W → Prop)
    (pool : Finset I)
    (h : ∀ k, ∃ s : Finset I, s ⊆ pool ∧ Positive (withObs (f k) s) c q) :
    ∃ s : Finset I, Optimal (UniformPositive f c q) pool s :=
  optimal_exists _ pool ((uniform_feasibility f c q pool).mpr h)

theorem uniform_obstruction (f : K → Baseline C I W) (k : K)
    (c d : C) (q : W → Prop) (pool s : Finset I) (hs : s ⊆ pool)
    (hd : Bad (f k) q d)
    (he : ∀ i, i ∈ pool → ((f k).evidence i c ↔ (f k).evidence i d)) :
    ¬ UniformPositive f c q s :=
  fun h => unresolved_obstruction (f k) c d q pool s hs hd he (h k)

theorem uniform_restrict {J : Type} (f : K → Baseline C I W) (g : J → K)
    (c : C) (q : W → Prop) (s : Finset I)
    (h : UniformPositive f c q s) :
    UniformPositive (fun j => f (g j)) c q s :=
  fun j => h (g j)

-- An optimal package need not be individually minimal in every
-- baseline. But each selected observation has a private witness
-- in at least one member of the family.
theorem uniform_private [DecidableEq I] (f : K → Baseline C I W)
    (c : C) (q : W → Prop) (pool s : Finset I)
    (h : Optimal (UniformPositive f c q) pool s) (i : I) (hi : i ∈ s) :
    ∃ k, PrivateWitness (f k) c q s i := by
  classical
  have hm := optimal_is_minimal _ pool s h
  have hnot := hm.2 (s.erase i) (Finset.erase_ssubset hi)
  have hk : ∃ k, ¬ Positive (withObs (f k) (s.erase i)) c q := by
    by_contra hn
    apply hnot
    intro k
    by_contra hnk
    exact hn ⟨k, hnk⟩
  obtain ⟨k, hk⟩ := hk
  have hp := hm.1 k
  have hnh : ¬ Hits (f k) c q (s.erase i) :=
    fun hh => hk ((positive_iff_hits (f k) c q _).mpr ⟨hp.1, hh⟩)
  have hex : ∃ d, Bad (f k) q d ∧
      ∀ j, j ∈ s.erase i → ((f k).evidence j c ↔ (f k).evidence j d) := by
    by_contra he
    apply hnh
    intro d hd
    by_contra hh
    apply he
    refine ⟨d, hd, ?_⟩
    intro j hj
    by_contra hne
    exact hh ⟨j, hj, hne⟩
  obtain ⟨d, hd, he⟩ := hex
  refine ⟨k, d, hd, ?_, ?_⟩
  · obtain ⟨j, hj, hs⟩ := ((positive_iff_hits (f k) c q s).mp hp).2 d hd
    by_cases hji : j = i
    · subst j
      exact hs
    · exact False.elim (hs (he j (Finset.mem_erase.mpr ⟨hji, hj⟩)))
  · intro j hj hji
    exact he j (Finset.mem_erase.mpr ⟨hji, hj⟩)

namespace Example
open OIT.ObservationSelection.Example

theorem singleton_optimal :
    Optimal (fun s => Positive (withObs baseline s) 0 target)
      (Finset.univ : Finset (Fin 3)) ({0} : Finset (Fin 3)) := by
  refine ⟨fun i _ => Finset.mem_univ i, singleton_minimal.1, ?_⟩
  intro t _ hp
  have hn : t.Nonempty := by
    rcases (center_exact t).mp hp with h0 | h12
    · exact ⟨0, h0⟩
    · exact ⟨1, h12.1⟩
  have hc := Finset.card_pos.mpr hn
  simpa using hc

theorem pair_not_optimal :
    ¬ Optimal (fun s => Positive (withObs baseline s) 0 target)
      (Finset.univ : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) := by
  intro h
  have hc := h.2.2 ({0} : Finset (Fin 3)) (fun i _ => Finset.mem_univ i)
    singleton_minimal.1
  exact (by decide : ¬ (({1, 2} : Finset (Fin 3)).card ≤
    ({0} : Finset (Fin 3)).card)) hc

theorem minimal_not_optimal :
    MinimalObs baseline 0 target ({1, 2} : Finset (Fin 3)) ∧
    ¬ Optimal (fun s => Positive (withObs baseline s) 0 target)
      (Finset.univ : Finset (Fin 3)) ({1, 2} : Finset (Fin 3)) :=
  ⟨pair_minimal, pair_not_optimal⟩

-- Same reconstruction, but an uninformative evidence language.
def blind : Baseline (Fin 3) (Fin 3) ObsWorld where
  admit := baseline.admit
  evidence := fun _ _ => False
  active := baseline.active
  models := baseline.models
  live := baseline.live

def family (k : Bool) : Baseline (Fin 3) (Fin 3) ObsWorld :=
  if k then blind else baseline

theorem blind_bad : Bad blind target 1 :=
  (bad_exact 1).mpr (by decide)

theorem no_uniform_package (s : Finset (Fin 3)) :
    ¬ UniformPositive family 0 target s := by
  intro h
  have hp : Positive (withObs blind s) 0 target := by
    simpa [family] using h true
  exact unresolved_obstruction blind 0 1 target s s (fun _ hi => hi)
    blind_bad (fun _ _ => Iff.rfl) hp

theorem local_optimum_not_uniform :
    Optimal (fun s => Positive (withObs baseline s) 0 target)
      (Finset.univ : Finset (Fin 3)) ({0} : Finset (Fin 3)) ∧
    ¬ UniformPositive family 0 target ({0} : Finset (Fin 3)) :=
  ⟨singleton_optimal, no_uniform_package _⟩

end Example
end OIT.ObservationOptimization

#print axioms OIT.ObservationOptimization.optimal_exists
#print axioms OIT.ObservationOptimization.optimal_is_minimal
#print axioms OIT.ObservationOptimization.optimal_obs_exists
#print axioms OIT.ObservationOptimization.optimal_obs_minimal
#print axioms OIT.ObservationOptimization.uniform_hits_exact
#print axioms OIT.ObservationOptimization.uniform_mono
#print axioms OIT.ObservationOptimization.uniform_feasibility
#print axioms OIT.ObservationOptimization.uniform_optimal_exists
#print axioms OIT.ObservationOptimization.uniform_obstruction
#print axioms OIT.ObservationOptimization.uniform_restrict
#print axioms OIT.ObservationOptimization.uniform_private
#print axioms OIT.ObservationOptimization.Example.singleton_optimal
#print axioms OIT.ObservationOptimization.Example.pair_not_optimal
#print axioms OIT.ObservationOptimization.Example.minimal_not_optimal
#print axioms OIT.ObservationOptimization.Example.blind_bad
#print axioms OIT.ObservationOptimization.Example.no_uniform_package
#print axioms OIT.ObservationOptimization.Example.local_optimum_not_uniform
#eval Lean.versionString

/-!
Phase VII: explicit relational first-order semantics with equality.
Syntax is indexed by the number of free variables; quantifiers bind
the newest variable (index zero). Relation symbols have arbitrary
specified finite arity, including zero. There are no function symbols.
Models have nonempty domains represented as subsets of an ambient
type D. Consequence is relative to this class, not automatically
unrestricted Tarskian consequence across all cardinalities.
The bridge is semantic, not an assertion of a decision procedure.
-/
namespace OIT.RelationalFOLBridge

open OIT.UnifiedFramework
open OIT.ObservationSelection
open OIT.CentralMetaTheorem (Agree)

inductive Formula (S : Type) (arity : S → Nat) : Nat → Type
  | equal {n : Nat} (i j : Fin n) : Formula S arity n
  | rel {n : Nat} (r : S) (args : Fin (arity r) → Fin n) : Formula S arity n
  | bot {n : Nat} : Formula S arity n
  | neg {n : Nat} (p : Formula S arity n) : Formula S arity n
  | conj {n : Nat} (p q : Formula S arity n) : Formula S arity n
  | all {n : Nat} (p : Formula S arity (n + 1)) : Formula S arity n

abbrev Sentence (S : Type) (arity : S → Nat) := Formula S arity 0

structure RelModel (S : Type) (arity : S → Nat) (D : Type) where
  domain : D → Prop
  nonempty : ∃ d, domain d
  interp : (r : S) → (Fin (arity r) → {d : D // domain d}) → Prop

variable {S D C I : Type} {arity : S → Nat}

def realize (M : RelModel S arity D) :
    {n : Nat} → Formula S arity n → (Fin n → {d : D // M.domain d}) → Prop
  | _, .equal i j, v => v i = v j
  | _, .rel r args, v => M.interp r (fun i => v (args i))
  | _, .bot, _ => False
  | _, .neg p, v => ¬ realize M p v
  | _, .conj p q, v => realize M p v ∧ realize M q v
  | _, .all p, v => ∀ d : {d : D // M.domain d}, realize M p (Fin.cases d v)

def Sat (M : RelModel S arity D) (p : Sentence S arity) : Prop :=
  realize M p (fun i => Fin.elim0 i)

abbrev Theory (S : Type) (arity : S → Nat) := Sentence S arity → Prop

def Models (T : Theory S arity) (M : RelModel S arity D) : Prop :=
  ∀ p, T p → Sat M p

def Satisfiable (D : Type) (T : Theory S arity) : Prop :=
  ∃ M : RelModel S arity D, Models T M

def Entails (D : Type) (T : Theory S arity) (p : Sentence S arity) : Prop :=
  ∀ M : RelModel S arity D, Models T M → Sat M p

def Add (T : Theory S arity) (p : Sentence S arity) : Theory S arity :=
  fun q => T q ∨ q = p

theorem sat_neg (M : RelModel S arity D) (p : Sentence S arity) :
    Sat M (.neg p) ↔ ¬ Sat M p := Iff.rfl

theorem models_add (T : Theory S arity) (p : Sentence S arity)
    (M : RelModel S arity D) :
    Models (Add T p) M ↔ Models T M ∧ Sat M p := by
  constructor
  · intro h
    exact ⟨fun q hq => h q (Or.inl hq), h p (Or.inr rfl)⟩
  · rintro ⟨ht, hp⟩ q (hq | hq)
    · exact ht q hq
    · subst q
      exact hp

theorem entails_iff_no_countermodel (T : Theory S arity) (p : Sentence S arity) :
    Entails D T p ↔ ¬ Satisfiable D (Add T (.neg p)) := by
  classical
  constructor
  · rintro h ⟨M, hM⟩
    obtain ⟨ht, hn⟩ := (models_add T (.neg p) M).mp hM
    exact (sat_neg M p).mp hn (h M ht)
  · intro h M ht
    by_contra hn
    exact h ⟨M, (models_add T (.neg p) M).mpr ⟨ht, (sat_neg M p).mpr hn⟩⟩

def fromTheories (D : Type) (T : C → Theory S arity)
    (admit : C → Prop) (ev : I → C → Prop) (active : I → Prop)
    (live : ∀ c, admit c → Satisfiable D (T c)) :
    Baseline C I (RelModel S arity D) where
  admit := admit
  evidence := ev
  active := active
  models := fun c M => Models (T c) M
  live := live

section Bridge

variable (T : C → Theory S arity)
variable (admit : C → Prop) (ev : I → C → Prop) (active : I → Prop)
variable (live : ∀ c, admit c → Satisfiable D (T c))

local notation "b" => fromTheories D T admit ev active live

theorem positive_exact (c : C) (p : Sentence S arity) :
    Positive b c (fun M => Sat M p) ↔
      admit c ∧ ∀ d, admit d → Agree ev active c d → Entails D (T d) p := by
  constructor
  · rintro ⟨hc, h⟩
    exact ⟨hc, fun d hd he M hm => h M ⟨d, hd, he, hm⟩⟩
  · rintro ⟨hc, h⟩
    refine ⟨hc, ?_⟩
    rintro M ⟨d, hd, he, hm⟩
    exact h d hd he M hm

theorem possible_exact (p : Sentence S arity) :
    Possible b (fun M => Sat M p) ↔
      ∃ c, admit c ∧ ∀ d, admit d → Agree ev active c d → Entails D (T d) p := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, (positive_exact T admit ev active live c p).mp hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, (positive_exact T admit ev active live c p).mpr hc⟩

theorem robust_exact (p : Sentence S arity) :
    Robust b (fun M => Sat M p) ↔
      (∃ c, admit c) ∧ ∀ d, admit d → Entails D (T d) p := by
  constructor
  · rintro ⟨hex, h⟩
    refine ⟨hex, ?_⟩
    intro d hd
    exact ((positive_exact T admit ev active live d p).mp (h d hd)).2 d hd
      (fun _ _ => Iff.rfl)
  · rintro ⟨hex, h⟩
    exact ⟨hex, fun c hc => (positive_exact T admit ev active live c p).mpr
      ⟨hc, fun d hd _ => h d hd⟩⟩

theorem bad_exact (d : C) (p : Sentence S arity) :
    Bad b (fun M => Sat M p) d ↔
      admit d ∧ Satisfiable D (Add (T d) (.neg p)) := by
  constructor
  · rintro ⟨hd, M, hm, hn⟩
    exact ⟨hd, M, (models_add (T d) (.neg p) M).mpr ⟨hm, (sat_neg M p).mpr hn⟩⟩
  · rintro ⟨hd, M, hm⟩
    obtain ⟨ht, hn⟩ := (models_add (T d) (.neg p) M).mp hm
    exact ⟨hd, M, ht, (sat_neg M p).mp hn⟩

theorem open_exact (c : C) (p : Sentence S arity) :
    Open b c (fun M => Sat M p) ↔
      admit c ∧
      (∃ d, admit d ∧ Agree ev active c d ∧ Satisfiable D (Add (T d) p)) ∧
      (∃ e, admit e ∧ Agree ev active c e ∧ Satisfiable D (Add (T e) (.neg p))) := by
  constructor
  · rintro ⟨hc, ⟨M, ⟨d, hd, he, hm⟩, hp⟩, ⟨N, ⟨e, hf, hg, hn⟩, hnp⟩⟩
    exact ⟨hc, ⟨d, hd, he, M, (models_add (T d) p M).mpr ⟨hm, hp⟩⟩,
      ⟨e, hf, hg, N, (models_add (T e) (.neg p) N).mpr ⟨hn, (sat_neg N p).mpr hnp⟩⟩⟩
  · rintro ⟨hc, ⟨d, hd, he, M, hm⟩, ⟨e, hf, hg, N, hn⟩⟩
    obtain ⟨ht, hp⟩ := (models_add (T d) p M).mp hm
    obtain ⟨hu, hnp⟩ := (models_add (T e) (.neg p) N).mp hn
    exact ⟨hc, ⟨M, ⟨d, hd, he, ht⟩, hp⟩,
      ⟨N, ⟨e, hf, hg, hu⟩, (sat_neg N p).mp hnp⟩⟩

theorem observation_exact (c : C) (p : Sentence S arity) (s : Finset I) :
    Positive (withObs b s) c (fun M => Sat M p) ↔
      admit c ∧ ∀ d, admit d → Satisfiable D (Add (T d) (.neg p)) →
        ∃ i, i ∈ s ∧ ¬ (ev i c ↔ ev i d) := by
  constructor
  · intro h
    obtain ⟨hc, hh⟩ := (positive_iff_hits b c (fun M => Sat M p) s).mp h
    exact ⟨hc, fun d hd hn => hh d ((bad_exact T admit ev active live d p).mpr ⟨hd, hn⟩)⟩
  · rintro ⟨hc, hh⟩
    refine (positive_iff_hits b c (fun M => Sat M p) s).mpr ⟨hc, ?_⟩
    intro d hd
    obtain ⟨ha, hn⟩ := (bad_exact T admit ev active live d p).mp hd
    exact hh d ha hn

-- Opposite witnesses may come from different compatible theories.
-- This is not a claim of independence within each individual theory.
theorem own_independence_implies_open (c : C) (p : Sentence S arity)
    (hc : admit c) (hp : Satisfiable D (Add (T c) p))
    (hn : Satisfiable D (Add (T c) (.neg p))) :
    Open b c (fun M => Sat M p) :=
  (open_exact T admit ev active live c p).mpr
    ⟨hc, ⟨c, hc, fun _ _ => Iff.rfl, hp⟩, ⟨c, hc, fun _ _ => Iff.rfl, hn⟩⟩

end Bridge

namespace Example

abbrev A : Unit → Nat := fun _ => 2
abbrev M := RelModel Unit A Bool

def singleton : M where
  domain := fun d => d = false
  nonempty := ⟨false, rfl⟩
  interp := fun _ _ => False

def doubleton : M where
  domain := fun _ => True
  nonempty := ⟨false, True.intro⟩
  interp := fun _ _ => False

def unique : Sentence Unit A :=
  .all (.all (.equal (0 : Fin 2) (1 : Fin 2)))

def emptyTheory : Theory Unit A := fun _ => False

theorem singleton_unique : Sat singleton unique := by
  change ∀ x : {d : Bool // d = false}, ∀ y : {d : Bool // d = false}, y = x
  intro x y
  exact Subtype.ext (y.property.trans x.property.symm)

theorem doubleton_not_unique : ¬ Sat doubleton unique := by
  change ¬ (∀ x : {d : Bool // True}, ∀ y : {d : Bool // True}, y = x)
  intro h
  have he := congrArg Subtype.val (h ⟨false, True.intro⟩ ⟨true, True.intro⟩)
  cases he

theorem empty_indeterminate :
    Satisfiable Bool (Add emptyTheory unique) ∧
    Satisfiable Bool (Add emptyTheory (.neg unique)) := by
  refine ⟨⟨singleton, (models_add emptyTheory unique singleton).mpr ⟨?_, singleton_unique⟩⟩,
    ⟨doubleton, (models_add emptyTheory (.neg unique) doubleton).mpr
      ⟨?_, (sat_neg doubleton unique).mpr doubleton_not_unique⟩⟩⟩
  · intro p hp
    exact False.elim hp
  · intro p hp
    exact False.elim hp

end Example
end OIT.RelationalFOLBridge

#print axioms OIT.RelationalFOLBridge.sat_neg
#print axioms OIT.RelationalFOLBridge.models_add
#print axioms OIT.RelationalFOLBridge.entails_iff_no_countermodel
#print axioms OIT.RelationalFOLBridge.positive_exact
#print axioms OIT.RelationalFOLBridge.possible_exact
#print axioms OIT.RelationalFOLBridge.robust_exact
#print axioms OIT.RelationalFOLBridge.bad_exact
#print axioms OIT.RelationalFOLBridge.open_exact
#print axioms OIT.RelationalFOLBridge.observation_exact
#print axioms OIT.RelationalFOLBridge.own_independence_implies_open
#print axioms OIT.RelationalFOLBridge.Example.singleton_unique
#print axioms OIT.RelationalFOLBridge.Example.doubleton_not_unique
#print axioms OIT.RelationalFOLBridge.Example.empty_indeterminate
#eval Lean.versionString

/-!
Phase VIII: text-anchored, explicitly partial reconstructions.

Aquinas, Summa theologiae I, q. 11, a. 3, respondeo, second argument
(from unlimited perfection), English Dominican translation:
https://www.newadvent.org/summa/1011.htm
Compare the Latin/English text:
https://aquinas101.thomisticinstitute.org/summa/first-part/q-11-the-unity-of-god
Textual commitments: divine perfection is unrestricted; distinct gods
would differ; a relevant difference is either a perfection or privation.
Reconstruction: a fixed vocabulary of perfection tokens, universal
possession by candidates, and separation by those tokens.
The separation condition is not claimed to be absent from the text:
it is an explicit reconstruction of a premise of the argument.
It is stronger than bare numerical distinctness. The result tests
the reduced base after that premise is withheld, not the full article.
The simplicity and world-order arguments are separate and not refuted.

Hegel, Encyclopedia Logic, section 156 and its Addition,
William Wallace translation, pp. 280-282:
https://www.gutenberg.org/files/55108/old/55108-h/55108-h.htm
The example contrasts one-way causation, reciprocal causation of
national customs and constitution, and their mediation in the concept.
Hegel explicitly regards reciprocity alone as explanatorily incomplete.
Reconstruction: two designated aspects, a causal relation, and a
distinct relation of conceptual grounding. A candidate common concept
is represented by an additional node. This reifies the concept for
the audit; it is not an attribution of a literal third entity to Hegel.
Both links from that candidate are independently tested.
Neither truth of Hegel's philosophy nor exhaustive textual fidelity
is asserted; the formal models isolate the inferential commitments.
-/
namespace OIT.TextAnchoredCases

open OIT.UnifiedFramework
open OIT.BaselineSensitivity (Support Restricted)

namespace Perfection

-- G marks candidates; P records possession of a perfection token.
structure World where
  G : Bool → Prop
  P : Bool → Bool → Prop

def Full (m : World) : Prop :=
  (∃ x, m.G x) ∧ ∀ x p, m.G x → m.P p x

def Separation (m : World) : Prop :=
  ∀ x y, m.G x → m.G y → x ≠ y →
    ∃ p, ¬ (m.P p x ↔ m.P p y)

def Unique (m : World) : Prop :=
  ∀ x y, m.G x → m.G y → x = y

theorem full_separation_unique (m : World) (hf : Full m)
    (hs : Separation m) : Unique m := by
  classical
  intro x y hx hy
  by_contra hn
  obtain ⟨p, hp⟩ := hs x y hx hy hn
  exact hp ⟨fun _ => hf.2 y p hy, fun _ => hf.2 x p hx⟩

theorem unique_separation (m : World) (hu : Unique m) : Separation m := by
  intro x y hx hy hn
  exact False.elim (hn (hu x y hx hy))

theorem separation_exact (m : World) (hf : Full m) :
    Separation m ↔ Unique m :=
  ⟨full_separation_unique m hf, unique_separation m⟩

def one : World where
  G := fun x => x = false
  P := fun _ _ => True

def two : World where
  G := fun _ => True
  P := fun _ _ => True

theorem one_full : Full one :=
  ⟨⟨false, rfl⟩, fun _ _ _ => True.intro⟩

theorem two_full : Full two :=
  ⟨⟨false, True.intro⟩, fun _ _ _ => True.intro⟩

theorem one_unique : Unique one := by
  intro x y hx hy
  exact hx.trans hy.symm

theorem two_not_unique : ¬ Unique two := by
  intro h
  exact (by decide : (false : Bool) ≠ true) (h false true True.intro True.intro)

def base : Baseline Unit Unit World where
  admit := fun _ => True
  evidence := fun _ _ => True
  active := fun _ => True
  models := fun _ => Full
  live := fun _ _ => ⟨one, one_full⟩

theorem cell_exact (m : World) : Cell base () m ↔ Full m := by
  constructor
  · rintro ⟨_, _, _, hm⟩
    exact hm
  · intro hm
    exact ⟨(), True.intro, fun _ _ => Iff.rfl, hm⟩

theorem reduced_open : Open base () Unique :=
  ⟨True.intro, ⟨one, (cell_exact one).mpr one_full, one_unique⟩,
    ⟨two, (cell_exact two).mpr two_full, two_not_unique⟩⟩

def bridge (_ : Unit) (m : World) : Prop := Separation m

theorem separation_support : Support base () bridge {()} Unique := by
  refine ⟨True.intro, ⟨one, (cell_exact one).mpr one_full, ?_⟩, ?_⟩
  · intro _ _
    exact unique_separation one one_unique
  · intro m h
    exact full_separation_unique m ((cell_exact m).mp h.1) (h.2 () (by decide))

theorem empty_not_support : ¬ Support base () bridge ∅ Unique := by
  intro h
  have hr : Restricted base () bridge ∅ two := by
    refine ⟨(cell_exact two).mpr two_full, ?_⟩
    intro i hi
    simp at hi
  exact two_not_unique (h.2.2 two hr)

end Perfection

namespace Reciprocity

structure World where
  cause : Fin 3 → Fin 3 → Prop
  ground : Fin 3 → Fin 3 → Prop
  concept : Fin 3 → Prop

-- 0 and 1 denote the two aspects; 2 is a candidate common concept.
def Reciprocal (m : World) : Prop :=
  m.cause 0 1 ∧ m.cause 1 0

def Mediated (m : World) : Prop :=
  ∃ z, z ≠ 0 ∧ z ≠ 1 ∧ m.concept z ∧ m.ground z 0 ∧ m.ground z 1

-- The declared candidate is available, but neither grounding link
-- is assumed by the reduced base.
def Base (m : World) : Prop := Reciprocal m ∧ m.concept 2

def bridge (i : Bool) (m : World) : Prop :=
  if i then m.ground 2 0 else m.ground 2 1

def sampleWorld (left right : Bool) : World where
  cause := fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
  ground := fun x y => x = 2 ∧ ((y = 0 ∧ left = true) ∨ (y = 1 ∧ right = true))
  concept := fun z => z = 2

theorem example_base (left right : Bool) : Base (sampleWorld left right) :=
  ⟨⟨Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, rfl⟩⟩, rfl⟩

theorem mediated_iff_links (m : World) (hm : Base m) :
    Mediated m ↔ m.ground 2 0 ∧ m.ground 2 1 := by
  constructor
  · rintro ⟨z, hz0, hz1, _, h0, h1⟩
    have hz : z = 2 := by
      fin_cases z <;> simp_all
    subst z
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨2, by decide, by decide, hm.2, h0, h1⟩

theorem example_mediated (left right : Bool) :
    Mediated (sampleWorld left right) ↔ left = true ∧ right = true := by
  rw [mediated_iff_links _ (example_base left right)]
  simp [sampleWorld]

theorem both_mediated : Mediated (sampleWorld true true) :=
  (example_mediated true true).mpr ⟨rfl, rfl⟩

theorem left_not_mediated : ¬ Mediated (sampleWorld true false) := by
  intro h
  exact (by decide : (false : Bool) ≠ true) ((example_mediated true false).mp h).2

theorem right_not_mediated : ¬ Mediated (sampleWorld false true) := by
  intro h
  exact (by decide : (false : Bool) ≠ true) ((example_mediated false true).mp h).1

def base : Baseline Unit Unit World where
  admit := fun _ => True
  evidence := fun _ _ => True
  active := fun _ => True
  models := fun _ => Base
  live := fun _ _ => ⟨sampleWorld true true, example_base true true⟩

theorem cell_exact (m : World) : Cell base () m ↔ Base m := by
  constructor
  · rintro ⟨_, _, _, hm⟩
    exact hm
  · intro hm
    exact ⟨(), True.intro, fun _ _ => Iff.rfl, hm⟩

theorem reciprocal_open : Open base () Mediated :=
  ⟨True.intro,
    ⟨sampleWorld true true, (cell_exact _).mpr (example_base true true), both_mediated⟩,
    ⟨sampleWorld true false, (cell_exact _).mpr (example_base true false), left_not_mediated⟩⟩

theorem joint_support : Support base () bridge {true, false} Mediated := by
  refine ⟨True.intro, ⟨sampleWorld true true, (cell_exact _).mpr (example_base true true), ?_⟩, ?_⟩
  · intro i _
    cases i <;> simp [bridge, sampleWorld]
  · intro m h
    apply (mediated_iff_links m ((cell_exact m).mp h.1)).mpr
    exact ⟨by simpa [bridge] using h.2 true (by decide),
      by simpa [bridge] using h.2 false (by decide)⟩

theorem left_not_support : ¬ Support base () bridge {true} Mediated := by
  intro h
  have hr : Restricted base () bridge {true} (sampleWorld true false) := by
    refine ⟨(cell_exact _).mpr (example_base true false), ?_⟩
    intro i hi
    have he := Finset.mem_singleton.mp hi
    subst i
    simp [bridge, sampleWorld]
  exact left_not_mediated (h.2.2 _ hr)

theorem right_not_support : ¬ Support base () bridge {false} Mediated := by
  intro h
  have hr : Restricted base () bridge {false} (sampleWorld false true) := by
    refine ⟨(cell_exact _).mpr (example_base false true), ?_⟩
    intro i hi
    have he := Finset.mem_singleton.mp hi
    subst i
    simp [bridge, sampleWorld]
  exact right_not_mediated (h.2.2 _ hr)

end Reciprocity

theorem textual_case_signature :
    Open Perfection.base () Perfection.Unique ∧
    Support Perfection.base () Perfection.bridge {()} Perfection.Unique ∧
    ¬ Support Perfection.base () Perfection.bridge ∅ Perfection.Unique ∧
    Open Reciprocity.base () Reciprocity.Mediated ∧
    Support Reciprocity.base () Reciprocity.bridge {true, false} Reciprocity.Mediated ∧
    ¬ Support Reciprocity.base () Reciprocity.bridge {true} Reciprocity.Mediated ∧
    ¬ Support Reciprocity.base () Reciprocity.bridge {false} Reciprocity.Mediated :=
  ⟨Perfection.reduced_open, Perfection.separation_support, Perfection.empty_not_support,
    Reciprocity.reciprocal_open, Reciprocity.joint_support,
    Reciprocity.left_not_support, Reciprocity.right_not_support⟩

end OIT.TextAnchoredCases

#print axioms OIT.TextAnchoredCases.Perfection.full_separation_unique
#print axioms OIT.TextAnchoredCases.Perfection.unique_separation
#print axioms OIT.TextAnchoredCases.Perfection.separation_exact
#print axioms OIT.TextAnchoredCases.Perfection.one_full
#print axioms OIT.TextAnchoredCases.Perfection.two_full
#print axioms OIT.TextAnchoredCases.Perfection.one_unique
#print axioms OIT.TextAnchoredCases.Perfection.two_not_unique
#print axioms OIT.TextAnchoredCases.Perfection.cell_exact
#print axioms OIT.TextAnchoredCases.Perfection.reduced_open
#print axioms OIT.TextAnchoredCases.Perfection.separation_support
#print axioms OIT.TextAnchoredCases.Perfection.empty_not_support
#print axioms OIT.TextAnchoredCases.Reciprocity.example_base
#print axioms OIT.TextAnchoredCases.Reciprocity.mediated_iff_links
#print axioms OIT.TextAnchoredCases.Reciprocity.example_mediated
#print axioms OIT.TextAnchoredCases.Reciprocity.both_mediated
#print axioms OIT.TextAnchoredCases.Reciprocity.left_not_mediated
#print axioms OIT.TextAnchoredCases.Reciprocity.right_not_mediated
#print axioms OIT.TextAnchoredCases.Reciprocity.cell_exact
#print axioms OIT.TextAnchoredCases.Reciprocity.reciprocal_open
#print axioms OIT.TextAnchoredCases.Reciprocity.joint_support
#print axioms OIT.TextAnchoredCases.Reciprocity.left_not_support
#print axioms OIT.TextAnchoredCases.Reciprocity.right_not_support
#print axioms OIT.TextAnchoredCases.textual_case_signature
#eval Lean.versionString

/-!
Final audit supplement: executable finite optimization with a supplied
decidable predicate. No classical decision oracle is installed here.
The algorithm enumerates every subset, then retains all feasible subsets
of least cardinality. It is exponential in the pool size (and compares
feasible candidates pairwise); no efficiency or unrestricted FOL
decidability claim is made.
-/
namespace OIT.FiniteObservationAlgorithm
open OIT.ObservationOptimization

variable {I : Type}

def feasible (P : Finset I → Prop) [DecidablePred P] (pool : Finset I) :
    Finset (Finset I) :=
  pool.powerset.filter P

def extract (P : Finset I → Prop) [DecidablePred P] (pool : Finset I) :
    Finset (Finset I) :=
  (feasible P pool).filter (fun s => ∀ t ∈ feasible P pool, s.card ≤ t.card)

theorem mem_feasible (P : Finset I → Prop) [DecidablePred P]
    (pool s : Finset I) :
    s ∈ feasible P pool ↔ s ⊆ pool ∧ P s := by
  simp [feasible]

theorem extract_exact (P : Finset I → Prop) [DecidablePred P]
    (pool s : Finset I) :
    s ∈ extract P pool ↔ Optimal P pool s := by
  constructor
  · intro h
    obtain ⟨hs, hm⟩ := Finset.mem_filter.mp h
    obtain ⟨hsub, hp⟩ := (mem_feasible P pool s).mp hs
    exact ⟨hsub, hp, fun t ht hpt => hm t ((mem_feasible P pool t).mpr ⟨ht, hpt⟩)⟩
  · rintro ⟨hs, hp, hm⟩
    apply Finset.mem_filter.mpr
    refine ⟨(mem_feasible P pool s).mpr ⟨hs, hp⟩, ?_⟩
    intro t ht
    obtain ⟨hsub, hpt⟩ := (mem_feasible P pool t).mp ht
    exact hm t hsub hpt

theorem extract_nonempty_exact (P : Finset I → Prop) [DecidablePred P]
    (pool : Finset I) :
    (extract P pool).Nonempty ↔ ∃ s : Finset I, s ⊆ pool ∧ P s := by
  constructor
  · rintro ⟨s, hs⟩
    have h := (extract_exact P pool s).mp hs
    exact ⟨s, h.1, h.2.1⟩
  · intro h
    obtain ⟨s, hs⟩ := optimal_exists P pool h
    exact ⟨s, (extract_exact P pool s).mpr hs⟩

-- Finite explicit Boolean incidence data. Each row represents a
-- certified bad criterion, or a (baseline, bad criterion) pair.
-- Completeness of the supplied rows is an external input.
def Covers {R : Type} (rows : Finset R) (hit : R → I → Bool)
    (s : Finset I) : Prop :=
  ∀ r ∈ rows, ∃ i ∈ s, hit r i = true

instance coversDecidable {R : Type} (rows : Finset R) (hit : R → I → Bool) :
    DecidablePred (Covers rows hit) :=
  fun s => inferInstanceAs (Decidable (∀ r ∈ rows, ∃ i ∈ s, hit r i = true))

def solve {R : Type} (rows : Finset R) (hit : R → I → Bool) (pool : Finset I) :
    Finset (Finset I) :=
  extract (Covers rows hit) pool

theorem solve_exact {R : Type} (rows : Finset R) (hit : R → I → Bool)
    (pool s : Finset I) :
    s ∈ solve rows hit pool ↔ Optimal (Covers rows hit) pool s :=
  extract_exact _ _ _

-- The connection to semantic licensing is conditional on an exact,
-- independently justified finite encoding of all relevant obstructions.
theorem certified_transfer {C W R : Type}
    (b : OIT.UnifiedFramework.Baseline C I W) (c : C) (q : W → Prop)
    (rows : Finset R) (hit : R → I → Bool) (pool s : Finset I)
    (h : ∀ t : Finset I, t ⊆ pool →
      (Covers rows hit t ↔ OIT.UnifiedFramework.Positive
        (OIT.ObservationSelection.withObs b t) c q)) :
    s ∈ solve rows hit pool ↔ Optimal
      (fun t => OIT.UnifiedFramework.Positive
        (OIT.ObservationSelection.withObs b t) c q) pool s := by
  rw [solve_exact]
  constructor
  · rintro ⟨hs, hp, hm⟩
    exact ⟨hs, (h s hs).mp hp, fun t ht hpt => hm t ht ((h t ht).mpr hpt)⟩
  · rintro ⟨hs, hp, hm⟩
    exact ⟨hs, (h s hs).mpr hp, fun t ht hpt => hm t ht ((h t ht).mp hpt)⟩

namespace Example
def rows : Finset Bool := {false, true}
def pool : Finset (Fin 3) := Finset.univ
def hit (r : Bool) (i : Fin 3) : Bool :=
  decide (i = 0 ∨ i = (if r then 2 else 1))

-- Observation 0 covers both rows, while 1 and 2 cover one each.
#eval (solve rows hit pool).card
theorem unique_optimum :
    solve rows hit pool = ({({0} : Finset (Fin 3))} : Finset (Finset (Fin 3))) := by
  decide

end Example
end OIT.FiniteObservationAlgorithm

#print axioms OIT.FiniteObservationAlgorithm.mem_feasible
#print axioms OIT.FiniteObservationAlgorithm.extract_exact
#print axioms OIT.FiniteObservationAlgorithm.extract_nonempty_exact
#print axioms OIT.FiniteObservationAlgorithm.solve_exact
#print axioms OIT.FiniteObservationAlgorithm.certified_transfer
#print axioms OIT.FiniteObservationAlgorithm.Example.unique_optimum
#eval Lean.versionString


/-! Review revision I: non-vacuity at the reporting boundary.
Raw admission is checked before constructing a live baseline. Empty
admission and admitted model-less criteria are distinct from evidential
indeterminacy. Opposite possible licenses in distinct cells are not
contradictory local licenses. All judgments remain relative to inputs. -/
namespace OIT.NonVacuityAudit

open OIT.UnifiedFramework
open OIT.CentralMetaTheorem (Agree Licensed Mixed)
open OIT.ObservationSelection (withObs Hits)
open OIT.ObservationOptimization (UniformPositive)

variable {C I W K : Type}

def Ready (a : C → Prop) (g : C → W → Prop) : Prop :=
  (∃ c, a c) ∧ ∀ c, a c → ∃ w, g c w

def EmptyAdmission (a : C → Prop) : Prop := ¬ ∃ c, a c

def DeadCriterion (a : C → Prop) (g : C → W → Prop) : Prop :=
  ∃ c, a c ∧ ¬ ∃ w, g c w

theorem admission_partition (a : C → Prop) (g : C → W → Prop) :
    EmptyAdmission a ∨ DeadCriterion a g ∨ Ready a g := by
  classical
  by_cases ha : ∃ c, a c
  · by_cases hl : ∀ c, a c → ∃ w, g c w
    · exact Or.inr (Or.inr ⟨ha, hl⟩)
    · right
      left
      by_contra hd
      apply hl
      intro c hc
      by_contra hw
      exact hd ⟨c, hc, hw⟩
  · exact Or.inl ha

theorem empty_dead_exclusive (a : C → Prop) (g : C → W → Prop)
    (he : EmptyAdmission a) (hd : DeadCriterion a g) : False := by
  obtain ⟨c, hc, _⟩ := hd
  exact he ⟨c, hc⟩

theorem ready_empty_exclusive (a : C → Prop) (g : C → W → Prop)
    (hr : Ready a g) (he : EmptyAdmission a) : False :=
  he hr.1

theorem ready_dead_exclusive (a : C → Prop) (g : C → W → Prop)
    (hr : Ready a g) (hd : DeadCriterion a g) : False := by
  obtain ⟨c, hc, hn⟩ := hd
  exact hn (hr.2 c hc)

def checkedBaseline (a : C → Prop) (e : I → C → Prop) (v : I → Prop)
    (g : C → W → Prop) (h : Ready a g) : Baseline C I W where
  admit := a
  evidence := e
  active := v
  models := g
  live := h.2

def GuardedLicense (a : C → Prop) (e : I → C → Prop) (v : I → Prop)
    (g : C → W → Prop) (q : W → Prop) : Prop :=
  Ready a g ∧ Licensed e v a g q

def GenuineIndeterminate (a : C → Prop) (e : I → C → Prop) (v : I → Prop)
    (g : C → W → Prop) (q : W → Prop) : Prop :=
  Ready a g ∧ ¬ Licensed e v a g q ∧
    ¬ Licensed e v a g (fun w => ¬ q w)

theorem guarded_mixed_exact (a : C → Prop) (e : I → C → Prop) (v : I → Prop)
    (g : C → W → Prop) (q : W → Prop) :
    GenuineIndeterminate a e v g q ↔ Ready a g ∧ Mixed e v a g q := by
  constructor
  · rintro ⟨hr, hp, hn⟩
    exact ⟨hr, (OIT.CentralMetaTheorem.bilateral_exact e v a g q).mp ⟨hp, hn⟩⟩
  · rintro ⟨hr, hm⟩
    exact ⟨hr, (OIT.CentralMetaTheorem.bilateral_exact e v a g q).mpr hm⟩

theorem guarded_license_exact (a : C → Prop) (e : I → C → Prop) (v : I → Prop)
    (g : C → W → Prop) (q : W → Prop) (hr : Ready a g) :
    GuardedLicense a e v g q ↔ Possible (checkedBaseline a e v g hr) q := by
  constructor
  · intro h
    exact (possible_central_exact (checkedBaseline a e v g hr) q).mpr h.2
  · intro h
    exact ⟨hr, (possible_central_exact (checkedBaseline a e v g hr) q).mp h⟩

theorem invalid_never_reports (a : C → Prop) (e : I → C → Prop) (v : I → Prop)
    (g : C → W → Prop) (q : W → Prop)
    (h : EmptyAdmission a ∨ DeadCriterion a g) :
    ¬ GuardedLicense a e v g q ∧
    ¬ GuardedLicense a e v g (fun w => ¬ q w) ∧
    ¬ GenuineIndeterminate a e v g q := by
  have hn : ¬ Ready a g := by
    intro hr
    cases h with
    | inl he => exact ready_empty_exclusive a g hr he
    | inr hd => exact ready_dead_exclusive a g hr hd
  exact ⟨fun hp => hn hp.1, fun hp => hn hp.1, fun hp => hn hp.1⟩

-- Four mutually distinguishable Boolean profiles on a live baseline.
inductive Verdict where
  | indeterminate | positiveOnly | negativeOnly | bilateral
  deriving DecidableEq

def Profile (b : Baseline C I W) (q : W → Prop) : Verdict → Prop
  | .indeterminate => ¬ Possible b q ∧ ¬ Possible b (fun w => ¬ q w)
  | .positiveOnly => Possible b q ∧ ¬ Possible b (fun w => ¬ q w)
  | .negativeOnly => ¬ Possible b q ∧ Possible b (fun w => ¬ q w)
  | .bilateral => Possible b q ∧ Possible b (fun w => ¬ q w)

def LiveProfile (b : Baseline C I W) (q : W → Prop) (v : Verdict) : Prop :=
  (∃ c, b.admit c) ∧ Profile b q v

theorem live_profile_unique (b : Baseline C I W) (q : W → Prop)
    (hl : ∃ c, b.admit c) : ∃! v, LiveProfile b q v := by
  classical
  by_cases hp : Possible b q <;> by_cases hn : Possible b (fun w => ¬ q w)
  · refine ⟨.bilateral, ⟨hl, hp, hn⟩, ?_⟩
    intro v hv
    cases v <;> simp_all [LiveProfile, Profile]
  · refine ⟨.positiveOnly, ⟨hl, hp, hn⟩, ?_⟩
    intro v hv
    cases v <;> simp_all [LiveProfile, Profile]
  · refine ⟨.negativeOnly, ⟨hl, hp, hn⟩, ?_⟩
    intro v hv
    cases v <;> simp_all [LiveProfile, Profile]
  · refine ⟨.indeterminate, ⟨hl, hp, hn⟩, ?_⟩
    intro v hv
    cases v <;> simp_all [LiveProfile, Profile]

theorem indeterminate_exact (b : Baseline C I W) (q : W → Prop) :
    LiveProfile b q .indeterminate ↔
      (∃ c, b.admit c) ∧ ∀ c, b.admit c → Open b c q := by
  change ((∃ c, b.admit c) ∧
    (¬ Possible b q ∧ ¬ Possible b (fun w => ¬ q w))) ↔ _
  constructor
  · rintro ⟨hl, h⟩
    exact ⟨hl, (OIT.UnifiedFramework.bilateral_exact b q).mp h⟩
  · rintro ⟨hl, h⟩
    exact ⟨hl, (OIT.UnifiedFramework.bilateral_exact b q).mpr h⟩

theorem bilateral_requires_distinct_cells (b : Baseline C I W) (q : W → Prop)
    (h : LiveProfile b q .bilateral) :
    ∃ c d, Positive b c q ∧ Positive b d (fun w => ¬ q w) ∧
      ¬ Agree b.evidence b.active c d := by
  obtain ⟨_, ⟨c, hc⟩, ⟨d, hd⟩⟩ := h
  refine ⟨c, d, hc, hd, ?_⟩
  intro he
  obtain ⟨w, hw⟩ := b.live d hd.1
  exact hd.2 w (own_model_in_cell b d w hd.1 hw) (hc.2 w ⟨d, hd.1, he, hw⟩)

def LiveUniform (f : K → Baseline C I W) (c : C) (q : W → Prop)
    (s : Finset I) : Prop := Nonempty K ∧ UniformPositive f c q s

theorem live_uniform_empty_rejects (f : K → Baseline C I W) (c : C)
    (q : W → Prop) (s : Finset I) (he : ¬ Nonempty K) :
    ¬ LiveUniform f c q s := fun h => he h.1

theorem live_uniform_hits_exact (f : K → Baseline C I W) (c : C)
    (q : W → Prop) (s : Finset I) :
    LiveUniform f c q s ↔
      Nonempty K ∧ ∀ k, (f k).admit c ∧ Hits (f k) c q s := by
  constructor
  · rintro ⟨hk, h⟩
    exact ⟨hk, (OIT.ObservationOptimization.uniform_hits_exact f c q s).mp h⟩
  · rintro ⟨hk, h⟩
    exact ⟨hk, (OIT.ObservationOptimization.uniform_hits_exact f c q s).mpr h⟩

theorem live_uniform_feasibility (f : K → Baseline C I W) (c : C)
    (q : W → Prop) (pool : Finset I) :
    (∃ s : Finset I, s ⊆ pool ∧ LiveUniform f c q s) ↔
      Nonempty K ∧ ∀ k, ∃ s : Finset I, s ⊆ pool ∧ Positive (withObs (f k) s) c q := by
  constructor
  · rintro ⟨s, hs, hk, hp⟩
    exact ⟨hk, fun k => ⟨s, hs, hp k⟩⟩
  · rintro ⟨hk, h⟩
    obtain ⟨s, hs, hp⟩ :=
      (OIT.ObservationOptimization.uniform_feasibility f c q pool).mpr h
    exact ⟨s, hs, hk, hp⟩

theorem empty_uniform_regression (f : Empty → Baseline C I W) (c : C)
    (q : W → Prop) (s : Finset I) :
    UniformPositive f c q s ∧ ¬ LiveUniform f c q s := by
  constructor
  · intro k
    exact Empty.elim k
  · intro h
    obtain ⟨k⟩ := h.1
    exact Empty.elim k

theorem empty_admission_regression (e : I → C → Prop) (v : I → Prop)
    (g : C → W → Prop) (q : W → Prop) :
    Mixed e v (fun _ => False) g q ∧
    ¬ GenuineIndeterminate (fun _ => False) e v g q := by
  exact ⟨fun _ h => False.elim h, fun h => by
    obtain ⟨_, hc⟩ := h.1.1
    exact hc⟩

theorem empty_model_regression :
    DeadCriterion (fun _ : Unit => True) (fun _ _ : Unit => False) ∧
    ¬ Ready (fun _ : Unit => True) (fun _ _ : Unit => False) := by
  have hd : DeadCriterion (fun _ : Unit => True) (fun _ _ : Unit => False) :=
    ⟨(), True.intro, fun ⟨_, h⟩ => h⟩
  exact ⟨hd, fun hr => ready_dead_exclusive _ _ hr hd⟩

end OIT.NonVacuityAudit

#print axioms OIT.NonVacuityAudit.admission_partition
#print axioms OIT.NonVacuityAudit.empty_dead_exclusive
#print axioms OIT.NonVacuityAudit.ready_empty_exclusive
#print axioms OIT.NonVacuityAudit.ready_dead_exclusive
#print axioms OIT.NonVacuityAudit.guarded_mixed_exact
#print axioms OIT.NonVacuityAudit.guarded_license_exact
#print axioms OIT.NonVacuityAudit.invalid_never_reports
#print axioms OIT.NonVacuityAudit.live_profile_unique
#print axioms OIT.NonVacuityAudit.indeterminate_exact
#print axioms OIT.NonVacuityAudit.bilateral_requires_distinct_cells
#print axioms OIT.NonVacuityAudit.live_uniform_empty_rejects
#print axioms OIT.NonVacuityAudit.live_uniform_hits_exact
#print axioms OIT.NonVacuityAudit.live_uniform_feasibility
#print axioms OIT.NonVacuityAudit.empty_uniform_regression
#print axioms OIT.NonVacuityAudit.empty_admission_regression
#print axioms OIT.NonVacuityAudit.empty_model_regression


/-!
Review revision II: exact Pawlak rough-set representation of the existing
UnifiedFramework baseline. This verifies an established mathematical
representation, not a claim of novelty. The carrier consists of admitted
criterion/model pairs; liveness is used to represent every admitted center.
-/
namespace OIT.RoughSetRepresentation

open OIT.CentralMetaTheorem (Agree)
open OIT.UnifiedFramework (Baseline Cell Positive Open Possible Robust)

variable {C I W : Type}

structure Point (b : Baseline C I W) where
  criterion : C
  world : W
  admitted : b.admit criterion
  satisfies : b.models criterion world

def related (b : Baseline C I W) (u v : Point b) : Prop :=
  Agree b.evidence b.active u.criterion v.criterion

theorem related_equivalence (b : Baseline C I W) :
    Equivalence (related b) := by
  constructor
  · intro u i hi
    exact Iff.rfl
  · intro u v h i hi
    exact (h i hi).symm
  · intro u v t h₁ h₂ i hi
    exact (h₁ i hi).trans (h₂ i hi)

def Lower (b : Baseline C I W) (X : Point b → Prop) (u : Point b) : Prop :=
  ∀ v, related b u v → X v

def Upper (b : Baseline C I W) (X : Point b → Prop) (u : Point b) : Prop :=
  ∃ v, related b u v ∧ X v

def Lift (b : Baseline C I W) (q : W → Prop) (u : Point b) : Prop :=
  q u.world

theorem projection_exact (b : Baseline C I W) (u : Point b) (w : W) :
    Cell b u.criterion w ↔ ∃ v : Point b, related b u v ∧ v.world = w := by
  constructor
  · rintro ⟨d, hd, he, hw⟩
    exact ⟨⟨d, w, hd, hw⟩, he, rfl⟩
  · rintro ⟨v, hv, he⟩
    exact ⟨v.criterion, v.admitted, hv, he ▸ v.satisfies⟩

theorem positive_lower_exact (b : Baseline C I W) (u : Point b) (q : W → Prop) :
    Positive b u.criterion q ↔ Lower b (Lift b q) u := by
  constructor
  · intro h v hv
    exact h.2 v.world ⟨v.criterion, v.admitted, hv, v.satisfies⟩
  · intro h
    refine ⟨u.admitted, ?_⟩
    intro w hw
    obtain ⟨v, hv, he⟩ := (projection_exact b u w).mp hw
    have hq : q v.world := h v hv
    exact he ▸ hq

theorem negative_lower_exact (b : Baseline C I W) (u : Point b) (q : W → Prop) :
    Positive b u.criterion (fun w => ¬ q w) ↔
      Lower b (fun v => ¬ Lift b q v) u :=
  positive_lower_exact b u (fun w => ¬ q w)

theorem upper_exact (b : Baseline C I W) (u : Point b) (q : W → Prop) :
    Upper b (Lift b q) u ↔ ∃ w, Cell b u.criterion w ∧ q w := by
  constructor
  · rintro ⟨v, hv, hq⟩
    exact ⟨v.world, ⟨v.criterion, v.admitted, hv, v.satisfies⟩, hq⟩
  · rintro ⟨w, hw, hq⟩
    obtain ⟨v, hv, he⟩ := (projection_exact b u w).mp hw
    refine ⟨v, hv, ?_⟩
    change q v.world
    rw [he]
    exact hq

theorem open_boundary_exact (b : Baseline C I W) (u : Point b) (q : W → Prop) :
    Open b u.criterion q ↔ Upper b (Lift b q) u ∧ ¬ Lower b (Lift b q) u := by
  classical
  constructor
  · intro h
    refine ⟨(upper_exact b u q).mpr h.2.1, ?_⟩
    intro hl
    obtain ⟨w, hw, hn⟩ := h.2.2
    have hp := (positive_lower_exact b u q).mpr hl
    exact hn (hp.2 w hw)
  · rintro ⟨hu, hn⟩
    refine ⟨u.admitted, (upper_exact b u q).mp hu, ?_⟩
    by_contra h
    apply hn
    apply (positive_lower_exact b u q).mp
    refine ⟨u.admitted, ?_⟩
    intro w hw
    by_contra hq
    exact h ⟨w, hw, hq⟩

theorem possible_lower_nonempty (b : Baseline C I W) (q : W → Prop) :
    Possible b q ↔ ∃ u : Point b, Lower b (Lift b q) u := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨w, hw⟩ := b.live c hc.1
    let u : Point b := ⟨c, w, hc.1, hw⟩
    exact ⟨u, (positive_lower_exact b u q).mp hc⟩
  · rintro ⟨u, hu⟩
    exact ⟨u.criterion, (positive_lower_exact b u q).mpr hu⟩

theorem robust_lower_full (b : Baseline C I W) (q : W → Prop) :
    Robust b q ↔ Nonempty (Point b) ∧ ∀ u : Point b, Lower b (Lift b q) u := by
  constructor
  · rintro ⟨⟨c, hc⟩, h⟩
    obtain ⟨w, hw⟩ := b.live c hc
    exact ⟨⟨⟨c, w, hc, hw⟩⟩, fun u =>
      (positive_lower_exact b u q).mp (h u.criterion u.admitted)⟩
  · rintro ⟨⟨u⟩, h⟩
    refine ⟨⟨u.criterion, u.admitted⟩, ?_⟩
    intro c hc
    obtain ⟨w, hw⟩ := b.live c hc
    let v : Point b := ⟨c, w, hc, hw⟩
    exact (positive_lower_exact b v q).mpr (h v)

-- Converse: arbitrary equivalence spaces can be encoded by active
-- observations indexed by the elements of the space.
variable {U : Type}

def fromEquivalence (R : U → U → Prop) : Baseline U U U where
  admit := fun _ => True
  evidence := R
  active := fun _ => True
  models := fun c w => c = w
  live := fun c _ => ⟨c, rfl⟩

theorem converse_agreement (R : U → U → Prop) (hR : Equivalence R) (c d : U) :
    Agree (fromEquivalence R).evidence (fromEquivalence R).active c d ↔ R c d := by
  constructor
  · intro h
    exact (h c True.intro).mp (hR.refl c)
  · intro h i _
    exact ⟨fun hc => hR.trans hc h, fun hd => hR.trans hd (hR.symm h)⟩

theorem converse_cell_exact (R : U → U → Prop) (hR : Equivalence R) (c w : U) :
    Cell (fromEquivalence R) c w ↔ R c w := by
  constructor
  · rintro ⟨d, _, he, hw⟩
    have hd : R c d := (converse_agreement R hR c d).mp he
    have hEq : d = w := hw
    exact hEq ▸ hd
  · intro h
    exact ⟨w, True.intro, (converse_agreement R hR c w).mpr h, rfl⟩

theorem converse_positive_exact (R : U → U → Prop) (hR : Equivalence R)
    (q : U → Prop) (c : U) :
    Positive (fromEquivalence R) c q ↔ ∀ w, R c w → q w := by
  constructor
  · intro h w hw
    exact h.2 w ((converse_cell_exact R hR c w).mpr hw)
  · intro h
    exact ⟨True.intro, fun w hw => h w ((converse_cell_exact R hR c w).mp hw)⟩

end OIT.RoughSetRepresentation

#print axioms OIT.RoughSetRepresentation.related_equivalence
#print axioms OIT.RoughSetRepresentation.projection_exact
#print axioms OIT.RoughSetRepresentation.positive_lower_exact
#print axioms OIT.RoughSetRepresentation.negative_lower_exact
#print axioms OIT.RoughSetRepresentation.upper_exact
#print axioms OIT.RoughSetRepresentation.open_boundary_exact
#print axioms OIT.RoughSetRepresentation.possible_lower_nonempty
#print axioms OIT.RoughSetRepresentation.robust_lower_full
#print axioms OIT.RoughSetRepresentation.converse_agreement
#print axioms OIT.RoughSetRepresentation.converse_cell_exact
#print axioms OIT.RoughSetRepresentation.converse_positive_exact


/-!
Review revision III: model-class restriction and sampling fidelity.
A live restriction preserves counterexamples in the upward direction,
but positive verdicts may fail to transfer. Exact local verdicts for
a fixed target require preservation of both existential polarities.
The bounded natural-number example is a model-class sampling example,
not a theorem that every first-order sentence has a finite model.
-/
namespace OIT.ModelClassRestriction

open OIT.UnifiedFramework (Baseline Cell Positive Open Possible Robust)

variable {C I W : Type}

def restrict (b : Baseline C I W) (keep : C → W → Prop)
    (live : ∀ c, b.admit c → ∃ w, b.models c w ∧ keep c w) :
    Baseline C I W where
  admit := b.admit
  evidence := b.evidence
  active := b.active
  models := fun c w => b.models c w ∧ keep c w
  live := live

theorem cell_subset (b : Baseline C I W) (keep : C → W → Prop)
    (h : ∀ c, b.admit c → ∃ w, b.models c w ∧ keep c w)
    (c : C) (w : W) :
    Cell (restrict b keep h) c w → Cell b c w := by
  rintro ⟨d, hd, he, hw, _⟩
  exact ⟨d, hd, he, hw⟩

theorem positive_down (b : Baseline C I W) (keep : C → W → Prop)
    (h : ∀ c, b.admit c → ∃ w, b.models c w ∧ keep c w)
    (c : C) (q : W → Prop) :
    Positive b c q → Positive (restrict b keep h) c q := by
  intro hp
  exact ⟨hp.1, fun w hw => hp.2 w (cell_subset b keep h c w hw)⟩

theorem open_up (b : Baseline C I W) (keep : C → W → Prop)
    (h : ∀ c, b.admit c → ∃ w, b.models c w ∧ keep c w)
    (c : C) (q : W → Prop) :
    Open (restrict b keep h) c q → Open b c q := by
  rintro ⟨hc, ⟨x, hx, hp⟩, ⟨y, hy, hn⟩⟩
  exact ⟨hc, ⟨x, cell_subset b keep h c x hx, hp⟩,
    ⟨y, cell_subset b keep h c y hy, hn⟩⟩

theorem possible_down (b : Baseline C I W) (keep : C → W → Prop)
    (h : ∀ c, b.admit c → ∃ w, b.models c w ∧ keep c w)
    (q : W → Prop) :
    Possible b q → Possible (restrict b keep h) q := by
  rintro ⟨c, hc⟩
  exact ⟨c, positive_down b keep h c q hc⟩

theorem robust_down (b : Baseline C I W) (keep : C → W → Prop)
    (h : ∀ c, b.admit c → ∃ w, b.models c w ∧ keep c w)
    (q : W → Prop) :
    Robust b q → Robust (restrict b keep h) q := by
  rintro ⟨hl, hr⟩
  exact ⟨hl, fun c hc => positive_down b keep h c q (hr c hc)⟩

def Witness (b : Baseline C I W) (c : C) (q : W → Prop) : Prop :=
  ∃ w, Cell b c w ∧ q w

theorem positive_no_counter (b : Baseline C I W) (c : C)
    (hc : b.admit c) (q : W → Prop) :
    Positive b c q ↔ ¬ Witness b c (fun w => ¬ q w) := by
  classical
  constructor
  · intro hp
    rintro ⟨w, hw, hn⟩
    exact hn (hp.2 w hw)
  · intro hn
    refine ⟨hc, ?_⟩
    intro w hw
    by_contra hq
    exact hn ⟨w, hw, hq⟩

theorem witness_up (b : Baseline C I W) (keep : C → W → Prop)
    (h : ∀ c, b.admit c → ∃ w, b.models c w ∧ keep c w)
    (c : C) (q : W → Prop) :
    Witness (restrict b keep h) c q → Witness b c q := by
  rintro ⟨w, hw, hq⟩
  exact ⟨w, cell_subset b keep h c w hw, hq⟩

theorem positive_transfer_iff (b : Baseline C I W) (keep : C → W → Prop)
    (h : ∀ c, b.admit c → ∃ w, b.models c w ∧ keep c w)
    (c : C) (hc : b.admit c) (q : W → Prop) :
    (Positive (restrict b keep h) c q → Positive b c q) ↔
    (Witness b c (fun w => ¬ q w) →
      Witness (restrict b keep h) c (fun w => ¬ q w)) := by
  classical
  constructor
  · intro ht hw
    by_contra hn
    have hp := (positive_no_counter (restrict b keep h) c hc q).mpr hn
    exact ((positive_no_counter b c hc q).mp (ht hp)) hw
  · intro ht hp
    apply (positive_no_counter b c hc q).mpr
    intro hw
    exact ((positive_no_counter (restrict b keep h) c hc q).mp hp) (ht hw)

def Covers (b s : Baseline C I W) (c : C) (q : W → Prop) : Prop :=
  (Witness b c q → Witness s c q) ∧
  (Witness b c (fun w => ¬ q w) → Witness s c (fun w => ¬ q w))

theorem coverage_exact (b : Baseline C I W) (keep : C → W → Prop)
    (h : ∀ c, b.admit c → ∃ w, b.models c w ∧ keep c w)
    (c : C) (hc : b.admit c) (q : W → Prop) :
    Covers b (restrict b keep h) c q ↔
      ((Positive (restrict b keep h) c q ↔ Positive b c q) ∧
      (Positive (restrict b keep h) c (fun w => ¬ q w) ↔
        Positive b c (fun w => ¬ q w))) := by
  classical
  let s := restrict b keep h
  have nn (t : Baseline C I W) :
      Witness t c (fun w => ¬ ¬ q w) ↔ Witness t c q := by
    constructor
    · rintro ⟨w, hw, hn⟩
      exact ⟨w, hw, Classical.byContradiction hn⟩
    · rintro ⟨w, hw, hp⟩
      exact ⟨w, hw, fun hn => hn hp⟩
  constructor
  · rintro ⟨hy, hn⟩
    refine ⟨⟨(positive_transfer_iff b keep h c hc q).mpr hn,
      positive_down b keep h c q⟩, ?_⟩
    refine ⟨(positive_transfer_iff b keep h c hc (fun w => ¬ q w)).mpr ?_,
      positive_down b keep h c (fun w => ¬ q w)⟩
    intro hw
    exact (nn s).mpr (hy ((nn b).mp hw))
  · rintro ⟨hp, hn⟩
    refine ⟨?_, (positive_transfer_iff b keep h c hc q).mp hp.mp⟩
    intro hw
    have ht := (positive_transfer_iff b keep h c hc (fun w => ¬ q w)).mp hn.mp
    exact (nn s).mp (ht ((nn b).mpr hw))

theorem coverage_open_exact (b : Baseline C I W) (keep : C → W → Prop)
    (h : ∀ c, b.admit c → ∃ w, b.models c w ∧ keep c w)
    (c : C) (q : W → Prop)
    (cov : Covers b (restrict b keep h) c q) :
    Open (restrict b keep h) c q ↔ Open b c q := by
  constructor
  · exact open_up b keep h c q
  · intro ho
    exact ⟨ho.1, cov.1 ho.2.1, cov.2 ho.2.2⟩

namespace BoundedExample

def full : Baseline Unit Unit Nat where
  admit := fun _ => True
  evidence := fun _ _ => True
  active := fun _ => True
  models := fun _ _ => True
  live := fun _ _ => ⟨0, True.intro⟩

def bounded (n : Nat) : Baseline Unit Unit Nat :=
  restrict full (fun _ w => w ≤ n)
    (fun _ _ => ⟨0, True.intro, Nat.zero_le n⟩)

def target (n : Nat) (w : Nat) : Prop := w ≤ n

theorem bounded_positive (n : Nat) : Positive (bounded n) () (target n) := by
  refine ⟨True.intro, ?_⟩
  rintro w ⟨d, hd, he, hw⟩
  exact hw.2

theorem full_open (n : Nat) : Open full () (target n) := by
  refine ⟨True.intro, ⟨0, ⟨(), True.intro, ?_, True.intro⟩, Nat.zero_le n⟩,
    ⟨n+1, ⟨(), True.intro, ?_, True.intro⟩, ?_⟩⟩
  · intro i hi
    exact Iff.rfl
  · intro i hi
    exact Iff.rfl
  · unfold target
    omega

theorem every_bound_can_miss (n : Nat) :
    Positive (bounded n) () (target n) ∧ Open full () (target n) ∧
    ¬ Positive full () (target n) :=
  ⟨bounded_positive n, full_open n,
    OIT.UnifiedFramework.open_blocks_positive full () (target n) (full_open n)⟩

end BoundedExample
end OIT.ModelClassRestriction

#print axioms OIT.ModelClassRestriction.cell_subset
#print axioms OIT.ModelClassRestriction.positive_down
#print axioms OIT.ModelClassRestriction.open_up
#print axioms OIT.ModelClassRestriction.possible_down
#print axioms OIT.ModelClassRestriction.robust_down
#print axioms OIT.ModelClassRestriction.positive_no_counter
#print axioms OIT.ModelClassRestriction.witness_up
#print axioms OIT.ModelClassRestriction.positive_transfer_iff
#print axioms OIT.ModelClassRestriction.coverage_exact
#print axioms OIT.ModelClassRestriction.coverage_open_exact
#print axioms OIT.ModelClassRestriction.BoundedExample.bounded_positive
#print axioms OIT.ModelClassRestriction.BoundedExample.full_open
#print axioms OIT.ModelClassRestriction.BoundedExample.every_bound_can_miss


/-!
Third review cycle, I: object-language reconstruction of the second
argument in Aquinas, ST I q.11 a.3, respondeo (perfection).
Source: https://www.newadvent.org/summa/1011.htm
Only the second of three arguments is reconstructed. God existence is
a contextual premise, not proved here. Perfections are represented by
individuals satisfying a unary sort predicate; this is an interpretive
encoding choice, not a claim that Aquinas reifies perfection tokens.
No claim of historical completeness or independent warrant.
-/
namespace OIT.AquinasPerfectionFOL

open OIT.RelationalFOLBridge

inductive Symbol where
  | god
  | perfection
  | has
  deriving DecidableEq

def arity : Symbol → Nat
  | .god => 1
  | .perfection => 1
  | .has => 2

abbrev F (n : Nat) := Formula Symbol arity n
abbrev S := Sentence Symbol arity
abbrev T := Theory Symbol arity
abbrev M (D : Type) := RelModel Symbol arity D

def god {n : Nat} (x : Fin n) : F n := .rel .god (fun _ => x)
def perf {n : Nat} (p : Fin n) : F n := .rel .perfection (fun _ => p)
def has {n : Nat} (p x : Fin n) : F n :=
  .rel .has (fun i => if i.val = 0 then p else x)

def impF {n : Nat} (p q : F n) : F n := .neg (.conj p (.neg q))
def iffF {n : Nat} (p q : F n) : F n := .conj (impF p q) (impF q p)
def exF {n : Nat} (p : F (n+1)) : F n := .neg (.all (.neg p))

def existsGod : S := exF (god 0)
def existsPerfection : S := exF (perf 0)
def full : S :=
  .all (.all (impF (.conj (god 1) (perf 0)) (has 0 1)))
def separation : S :=
  .all (.all (impF
    (.conj (god 1) (.conj (god 0) (.neg (.equal 1 0))))
    (exF (.conj (perf 0) (.neg (iffF (has 0 2) (has 0 1)))))))
def unique : S := .all (.all (impF (.conj (god 1) (god 0)) (.equal 1 0)))

variable {D : Type}

abbrev Dom (m : M D) := {d : D // m.domain d}

def G (m : M D) (x : Dom m) : Prop := m.interp .god (fun _ => x)
def K (m : M D) (p : Dom m) : Prop := m.interp .perfection (fun _ => p)
def H (m : M D) (p x : Dom m) : Prop :=
  m.interp .has (fun i => if i.val = 0 then p else x)

theorem realize_god (m : M D) {n : Nat} (x : Fin n) (v : Fin n → Dom m) :
    realize m (god x) v ↔ G m (v x) := Iff.rfl

theorem realize_perf (m : M D) {n : Nat} (p : Fin n) (v : Fin n → Dom m) :
    realize m (perf p) v ↔ K m (v p) := Iff.rfl

theorem realize_has (m : M D) {n : Nat} (p x : Fin n) (v : Fin n → Dom m) :
    realize m (has p x) v ↔ H m (v p) (v x) := by
  have he : (fun i : Fin (arity Symbol.has) => v (if i.val = 0 then p else x)) =
      (fun i : Fin (arity Symbol.has) => if i.val = 0 then v p else v x) := by
    funext i
    by_cases hi : i.val = 0 <;> simp [hi]
  change m.interp .has (fun i => v (if i.val = 0 then p else x)) ↔
    m.interp .has (fun i => if i.val = 0 then v p else v x)
  have hp := congrArg (m.interp Symbol.has) he
  exact ⟨fun h => Eq.mp hp h, fun h => Eq.mpr hp h⟩

theorem realize_imp (m : M D) {n : Nat} (p q : F n) (v : Fin n → Dom m) :
    realize m (impF p q) v ↔ (realize m p v → realize m q v) := by
  classical
  change (¬ (realize m p v ∧ ¬ realize m q v)) ↔ _
  tauto

theorem realize_iff (m : M D) {n : Nat} (p q : F n) (v : Fin n → Dom m) :
    realize m (iffF p q) v ↔ (realize m p v ↔ realize m q v) := by
  change (realize m (impF p q) v ∧ realize m (impF q p) v) ↔ _
  rw [realize_imp, realize_imp]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

theorem realize_ex (m : M D) {n : Nat} (p : F (n+1)) (v : Fin n → Dom m) :
    realize m (exF p) v ↔ ∃ d : Dom m, realize m p (Fin.cases d v) := by
  classical
  change (¬ ∀ d : Dom m, ¬ realize m p (Fin.cases d v)) ↔ _
  constructor
  · intro h
    by_contra hn
    apply h
    intro d hd
    exact hn ⟨d, hd⟩
  · rintro ⟨d, hd⟩ h
    exact h d hd

theorem exists_god_exact (m : M D) : Sat m existsGod ↔ ∃ x, G m x := by
  simp only [Sat, existsGod, realize_ex, realize_god] <;> rfl

theorem exists_perfection_exact (m : M D) :
    Sat m existsPerfection ↔ ∃ p, K m p := by
  simp only [Sat, existsPerfection, realize_ex, realize_perf] <;> rfl

theorem full_exact (m : M D) :
    Sat m full ↔ ∀ x p, (G m x ∧ K m p) → H m p x := by
  simp only [Sat, full, realize, realize_imp, realize_god, realize_perf, realize_has] <;> rfl

theorem separation_exact (m : M D) :
    Sat m separation ↔ ∀ x y, (G m x ∧ G m y ∧ x ≠ y) →
      ∃ p, K m p ∧ ¬ (H m p x ↔ H m p y) := by
  simp only [Sat, separation, realize, realize_imp, realize_ex, realize_iff,
    realize_god, realize_perf, realize_has] <;> rfl

theorem unique_exact (m : M D) :
    Sat m unique ↔ ∀ x y, (G m x ∧ G m y) → x = y := by
  simp only [Sat, unique, realize, realize_imp, realize_god] <;> rfl

def reduced : T := fun s => s = existsGod ∨ s = full
def complete : T := Add reduced separation
def withPerfections : T := Add complete existsPerfection

theorem full_and_separation (m : M D) (hf : Sat m full)
    (hs : Sat m separation) : Sat m unique := by
  classical
  apply (unique_exact m).mpr
  intro x y hg
  by_contra hn
  obtain ⟨p, hk, hd⟩ := (separation_exact m).mp hs x y ⟨hg.1, hg.2, hn⟩
  have hx := (full_exact m).mp hf x p ⟨hg.1, hk⟩
  have hy := (full_exact m).mp hf y p ⟨hg.2, hk⟩
  exact hd ⟨fun _ => hy, fun _ => hx⟩

theorem unique_implies_separation (m : M D) (hu : Sat m unique) :
    Sat m separation := by
  apply (separation_exact m).mpr
  intro x y hg
  exact False.elim (hg.2.2 ((unique_exact m).mp hu x y ⟨hg.1, hg.2.1⟩))

theorem relative_equivalence (m : M D) (hf : Sat m full) :
    Sat m separation ↔ Sat m unique :=
  ⟨full_and_separation m hf, unique_implies_separation m⟩

theorem complete_entails_unique (D : Type) : Entails D complete unique := by
  intro m hm
  obtain ⟨hr, hs⟩ := (models_add reduced separation m).mp hm
  exact full_and_separation m (hr full (Or.inr rfl)) hs

theorem complete_entails_exists (D : Type) : Entails D complete existsGod := by
  intro m hm
  exact ((models_add reduced separation m).mp hm).1 existsGod (Or.inl rfl)

theorem with_perfections_entails_unique (D : Type) :
    Entails D withPerfections unique := by
  intro m hm
  exact complete_entails_unique D m ((models_add complete existsPerfection m).mp hm).1

end OIT.AquinasPerfectionFOL

#print axioms OIT.AquinasPerfectionFOL.realize_god
#print axioms OIT.AquinasPerfectionFOL.realize_perf
#print axioms OIT.AquinasPerfectionFOL.realize_has
#print axioms OIT.AquinasPerfectionFOL.realize_imp
#print axioms OIT.AquinasPerfectionFOL.realize_iff
#print axioms OIT.AquinasPerfectionFOL.realize_ex
#print axioms OIT.AquinasPerfectionFOL.exists_god_exact
#print axioms OIT.AquinasPerfectionFOL.exists_perfection_exact
#print axioms OIT.AquinasPerfectionFOL.full_exact
#print axioms OIT.AquinasPerfectionFOL.separation_exact
#print axioms OIT.AquinasPerfectionFOL.unique_exact
#print axioms OIT.AquinasPerfectionFOL.full_and_separation
#print axioms OIT.AquinasPerfectionFOL.unique_implies_separation
#print axioms OIT.AquinasPerfectionFOL.relative_equivalence
#print axioms OIT.AquinasPerfectionFOL.complete_entails_unique
#print axioms OIT.AquinasPerfectionFOL.complete_entails_exists
#print axioms OIT.AquinasPerfectionFOL.with_perfections_entails_unique


/-!
Third review cycle II: an actual application of RelationalFOLBridge.
The witnesses have a four-element domain, with distinct candidate and
perfection-token roles. Entailment for the full theory is not bounded
to these witnesses. Evidence records adoption of a premise; it does
not constitute independent evidence for that premise.
-/
namespace OIT.AquinasFOLAudit

open OIT.RelationalFOLBridge
open OIT.AquinasPerfectionFOL
open OIT.UnifiedFramework (Baseline Cell Positive Open Possible Robust own_model_in_cell)

def makeModel (g : Fin 4 → Prop) : M (Fin 4) where
  domain := fun _ => True
  nonempty := ⟨0, True.intro⟩
  interp := fun r =>
    match r with
    | .god => fun a => g (a ⟨0, Nat.zero_lt_succ 0⟩).val
    | .perfection => fun a =>
        (a ⟨0, Nat.zero_lt_succ 0⟩).val = 2 ∨
        (a ⟨0, Nat.zero_lt_succ 0⟩).val = 3
    | .has => fun _ => True

def one : M (Fin 4) := makeModel (fun x => x = 0)
def two : M (Fin 4) := makeModel (fun x => x = 0 ∨ x = 1)

theorem one_exists : Sat one existsGod :=
  (exists_god_exact one).mpr ⟨⟨0, True.intro⟩, rfl⟩

theorem two_exists : Sat two existsGod :=
  (exists_god_exact two).mpr ⟨⟨0, True.intro⟩, Or.inl rfl⟩

theorem one_perfections : Sat one existsPerfection :=
  (exists_perfection_exact one).mpr ⟨⟨2, True.intro⟩, Or.inl rfl⟩

theorem two_perfections : Sat two existsPerfection :=
  (exists_perfection_exact two).mpr ⟨⟨2, True.intro⟩, Or.inl rfl⟩

theorem one_full : Sat one full :=
  (full_exact one).mpr (fun _ _ _ => True.intro)

theorem two_full : Sat two full :=
  (full_exact two).mpr (fun _ _ _ => True.intro)

theorem one_unique : Sat one unique := by
  apply (unique_exact one).mpr
  intro x y h
  have hx : x.val = (0 : Fin 4) := h.1
  have hy : y.val = (0 : Fin 4) := h.2
  exact Subtype.ext (hx.trans hy.symm)

theorem two_not_unique : ¬ Sat two unique := by
  intro h
  have he := (unique_exact two).mp h ⟨0, True.intro⟩ ⟨1, True.intro⟩
    ⟨Or.inl rfl, Or.inr rfl⟩
  have hv : (0 : Fin 4) = 1 := congrArg Subtype.val he
  exact (by decide : (0 : Fin 4) ≠ 1) hv

theorem one_reduced : Models reduced one := by
  intro p hp
  rcases hp with hp | hp
  · subst p
    exact one_exists
  · subst p
    exact one_full

theorem two_reduced : Models reduced two := by
  intro p hp
  rcases hp with hp | hp
  · subst p
    exact two_exists
  · subst p
    exact two_full

theorem one_complete : Models complete one :=
  (models_add reduced separation one).mpr
    ⟨one_reduced, unique_implies_separation one one_unique⟩

theorem complete_live : Satisfiable (Fin 4) withPerfections :=
  ⟨one, (models_add complete existsPerfection one).mpr
    ⟨one_complete, one_perfections⟩⟩

-- The same object-language theory admits both target polarities,
-- even with a nonempty perfection predicate.
theorem reduced_both_polarities :
    Satisfiable (Fin 4) (Add (Add reduced existsPerfection) unique) ∧
    Satisfiable (Fin 4) (Add (Add reduced existsPerfection) (.neg unique)) := by
  exact ⟨⟨one, (models_add (Add reduced existsPerfection) unique one).mpr
    ⟨(models_add reduced existsPerfection one).mpr
      ⟨one_reduced, one_perfections⟩, one_unique⟩⟩,
    ⟨two, (models_add (Add reduced existsPerfection) (.neg unique) two).mpr
      ⟨(models_add reduced existsPerfection two).mpr
        ⟨two_reduced, two_perfections⟩, (sat_neg two unique).mpr two_not_unique⟩⟩⟩

-- true retains separation; false omits separation.
-- Both criteria explicitly require at least one perfection token.
def theories (c : Bool) : T :=
  if c = true then withPerfections else Add reduced existsPerfection

def evidence (_ : Unit) (c : Bool) : Prop := c = true

theorem live : ∀ c : Bool, True → Satisfiable (Fin 4) (theories c) := by
  intro c _
  cases c
  · exact ⟨one, (models_add reduced existsPerfection one).mpr
      ⟨one_reduced, one_perfections⟩⟩
  · exact complete_live

def baseline (active : Prop) : Baseline Bool Unit (M (Fin 4)) :=
  fromTheories (Fin 4) theories (fun _ => True) evidence (fun _ => active) live

def target (m : M (Fin 4)) : Prop := Sat m unique

theorem reduced_open (active : Prop) : Open (baseline active) false target := by
  refine ⟨True.intro, ⟨one, ?_, one_unique⟩, ⟨two, ?_, two_not_unique⟩⟩
  · exact own_model_in_cell (baseline active) false one True.intro
      ((models_add reduced existsPerfection one).mpr ⟨one_reduced, one_perfections⟩)
  · exact own_model_in_cell (baseline active) false two True.intro
      ((models_add reduced existsPerfection two).mpr ⟨two_reduced, two_perfections⟩)

theorem coarse_open (c : Bool) : Open (baseline False) c target := by
  refine ⟨True.intro, ⟨one, ?_, one_unique⟩, ⟨two, ?_, two_not_unique⟩⟩
  · exact ⟨false, True.intro, fun _ h => False.elim h,
      (models_add reduced existsPerfection one).mpr ⟨one_reduced, one_perfections⟩⟩
  · exact ⟨false, True.intro, fun _ h => False.elim h,
      (models_add reduced existsPerfection two).mpr ⟨two_reduced, two_perfections⟩⟩

theorem fine_positive : Positive (baseline True) true target := by
  refine ⟨True.intro, ?_⟩
  rintro m ⟨d, _, he, hm⟩
  cases d
  · have hn : (false : Bool) = true := (he () True.intro).mp rfl
    cases hn
  · exact with_perfections_entails_unique (Fin 4) m hm

theorem coarse_not_possible : ¬ Possible (baseline False) target := by
  rintro ⟨c, hc⟩
  obtain ⟨m, hm, hn⟩ := (coarse_open c).2.2
  exact hn (hc.2 m hm)

theorem fine_possible : Possible (baseline True) target :=
  ⟨true, fine_positive⟩

theorem never_robust (active : Prop) : ¬ Robust (baseline active) target := by
  intro h
  obtain ⟨m, hm, hn⟩ := (reduced_open active).2.2
  exact hn ((h.2 false True.intro).2 m hm)

end OIT.AquinasFOLAudit

#print axioms OIT.AquinasFOLAudit.one_exists
#print axioms OIT.AquinasFOLAudit.two_exists
#print axioms OIT.AquinasFOLAudit.one_perfections
#print axioms OIT.AquinasFOLAudit.two_perfections
#print axioms OIT.AquinasFOLAudit.one_full
#print axioms OIT.AquinasFOLAudit.two_full
#print axioms OIT.AquinasFOLAudit.one_unique
#print axioms OIT.AquinasFOLAudit.two_not_unique
#print axioms OIT.AquinasFOLAudit.one_reduced
#print axioms OIT.AquinasFOLAudit.two_reduced
#print axioms OIT.AquinasFOLAudit.one_complete
#print axioms OIT.AquinasFOLAudit.complete_live
#print axioms OIT.AquinasFOLAudit.reduced_both_polarities
#print axioms OIT.AquinasFOLAudit.live
#print axioms OIT.AquinasFOLAudit.reduced_open
#print axioms OIT.AquinasFOLAudit.coarse_open
#print axioms OIT.AquinasFOLAudit.fine_positive
#print axioms OIT.AquinasFOLAudit.coarse_not_possible
#print axioms OIT.AquinasFOLAudit.fine_possible
#print axioms OIT.AquinasFOLAudit.never_robust



/-!
Third review cycle III: broaden the Aquinas reconstruction beyond a
single four-element carrier, and test negative as well as positive
licensing. The plural criterion is an explicit rival commitment, not
independent evidence for polytheism. The Nat models witness both
polarities on an actually infinite object domain. None of these tests
establishes the historical or epistemic adequacy of the chosen criteria.
-/
namespace OIT.AquinasFOLExpanded

open OIT.RelationalFOLBridge
open OIT.AquinasPerfectionFOL
open OIT.AquinasFOLAudit (one two one_reduced two_reduced one_perfections
  two_perfections one_unique two_not_unique complete_live)
open OIT.UnifiedFramework (Baseline Cell Positive Open Possible Robust own_model_in_cell)

-- A rival commitment with explicit existential witnesses in the object language.
def plural : S :=
  exF (exF (.conj (god 1) (.conj (god 0) (.neg (.equal 1 0)))))

theorem plural_exact {D : Type} (m : M D) :
    Sat m plural ↔ ∃ x y : Dom m, G m x ∧ G m y ∧ x ≠ y := by
  simp only [Sat, plural, realize_ex, realize, realize_god] <;> rfl

theorem plural_implies_not_unique {D : Type} (m : M D) (hp : Sat m plural) :
    ¬ Sat m unique := by
  intro hu
  obtain ⟨x, y, hx, hy, hne⟩ := (plural_exact m).mp hp
  exact hne ((unique_exact m).mp hu x y ⟨hx, hy⟩)

theorem not_unique_implies_plural {D : Type} (m : M D) (hu : ¬ Sat m unique) :
    Sat m plural := by
  classical
  apply (plural_exact m).mpr
  by_contra hn
  apply hu
  apply (unique_exact m).mpr
  intro x y hxy
  by_contra hne
  exact hn ⟨x, y, hxy.1, hxy.2, hne⟩

theorem plural_exact_negation {D : Type} (m : M D) :
    Sat m plural ↔ Sat m (.neg unique) :=
  ⟨fun h => (sat_neg m unique).mpr (plural_implies_not_unique m h),
    fun h => not_unique_implies_plural m ((sat_neg m unique).mp h)⟩

def weakTheory : T := Add reduced existsPerfection
def rivalTheory : T := Add weakTheory plural

theorem one_weak : Models weakTheory one :=
  (models_add reduced existsPerfection one).mpr ⟨one_reduced, one_perfections⟩

theorem two_weak : Models weakTheory two :=
  (models_add reduced existsPerfection two).mpr ⟨two_reduced, two_perfections⟩

theorem two_rival : Models rivalTheory two :=
  (models_add weakTheory plural two).mpr
    ⟨two_weak, not_unique_implies_plural two two_not_unique⟩

theorem rival_entails_negative (D : Type) : Entails D rivalTheory (.neg unique) := by
  intro m hm
  exact (plural_exact_negation m).mp ((models_add weakTheory plural m).mp hm).2

-- Infinite carrier; the domain predicate is everywhere true.
-- All candidate gods share all perfection tokens in these two models.
def makeNat (g : Nat → Prop) : M Nat where
  domain := fun _ => True
  nonempty := ⟨0, True.intro⟩
  interp := fun r =>
    match r with
    | .god => fun a => g (a ⟨0, Nat.zero_lt_succ 0⟩).val
    | .perfection => fun a =>
        (a ⟨0, Nat.zero_lt_succ 0⟩).val = 2 ∨
        (a ⟨0, Nat.zero_lt_succ 0⟩).val = 3
    | .has => fun _ => True

def natOne : M Nat := makeNat (fun x => x = 0)
def natTwo : M Nat := makeNat (fun x => x = 0 ∨ x = 1)

theorem natOne_domain_infinite_witness :
    Function.Injective (fun n : Nat => (⟨n, True.intro⟩ : Dom natOne)) := by
  intro a b h
  exact congrArg Subtype.val h

theorem natTwo_domain_infinite_witness :
    Function.Injective (fun n : Nat => (⟨n, True.intro⟩ : Dom natTwo)) := by
  intro a b h
  exact congrArg Subtype.val h

theorem natOne_weak : Models weakTheory natOne := by
  apply (models_add reduced existsPerfection natOne).mpr
  refine ⟨?_, (exists_perfection_exact natOne).mpr ⟨⟨2, True.intro⟩, Or.inl rfl⟩⟩
  intro p hp
  rcases hp with hp | hp
  · subst p
    exact (exists_god_exact natOne).mpr ⟨⟨0, True.intro⟩, rfl⟩
  · subst p
    exact (full_exact natOne).mpr (fun _ _ _ => True.intro)

theorem natTwo_weak : Models weakTheory natTwo := by
  apply (models_add reduced existsPerfection natTwo).mpr
  refine ⟨?_, (exists_perfection_exact natTwo).mpr ⟨⟨2, True.intro⟩, Or.inl rfl⟩⟩
  intro p hp
  rcases hp with hp | hp
  · subst p
    exact (exists_god_exact natTwo).mpr ⟨⟨0, True.intro⟩, Or.inl rfl⟩
  · subst p
    exact (full_exact natTwo).mpr (fun _ _ _ => True.intro)

theorem natOne_unique : Sat natOne unique := by
  apply (unique_exact natOne).mpr
  intro x y h
  have hx : x.val = (0 : Nat) := h.1
  have hy : y.val = (0 : Nat) := h.2
  exact Subtype.ext (hx.trans hy.symm)

theorem natTwo_plural : Sat natTwo plural := by
  apply (plural_exact natTwo).mpr
  refine ⟨⟨0, True.intro⟩, ⟨1, True.intro⟩, Or.inl rfl, Or.inr rfl, ?_⟩
  intro h
  have hv : (0 : Nat) = 1 := congrArg Subtype.val h
  exact (by decide : (0 : Nat) ≠ 1) hv

theorem nat_both_polarities :
    Satisfiable Nat (Add weakTheory unique) ∧
    Satisfiable Nat (Add weakTheory (.neg unique)) :=
  ⟨⟨natOne, (models_add weakTheory unique natOne).mpr ⟨natOne_weak, natOne_unique⟩⟩,
   ⟨natTwo, (models_add weakTheory (.neg unique) natTwo).mpr
     ⟨natTwo_weak, (plural_exact_negation natTwo).mp natTwo_plural⟩⟩⟩

theorem nat_complete_live : Satisfiable Nat withPerfections := by
  obtain ⟨hr, hp⟩ := (models_add reduced existsPerfection natOne).mp natOne_weak
  exact ⟨natOne, (models_add complete existsPerfection natOne).mpr
    ⟨(models_add reduced separation natOne).mpr
      ⟨hr, unique_implies_separation natOne natOne_unique⟩, hp⟩⟩

theorem nat_rival_live : Satisfiable Nat rivalTheory :=
  ⟨natTwo, (models_add weakTheory plural natTwo).mpr ⟨natTwo_weak, natTwo_plural⟩⟩

-- Three criteria: none = rival, some false = weak, some true = complete.
-- The observations identify premise adoption, not independent warrant.
abbrev Criterion := Option Bool

def theory : Criterion → T
  | none => rivalTheory
  | some false => weakTheory
  | some true => withPerfections

def evidence (i c : Criterion) : Prop := i = c

theorem live : ∀ c : Criterion, True → Satisfiable (Fin 4) (theory c) := by
  intro c _
  cases c with
  | none => exact ⟨two, two_rival⟩
  | some b =>
    cases b
    · exact ⟨one, one_weak⟩
    · exact complete_live

def baseline (active : Prop) : Baseline Criterion Criterion (M (Fin 4)) :=
  fromTheories (Fin 4) theory (fun _ => True) evidence (fun _ => active) live

def target (m : M (Fin 4)) : Prop := Sat m unique

theorem weak_open (active : Prop) : Open (baseline active) (some false) target :=
  ⟨True.intro,
    ⟨one, own_model_in_cell (baseline active) (some false) one True.intro one_weak, one_unique⟩,
    ⟨two, own_model_in_cell (baseline active) (some false) two True.intro two_weak, two_not_unique⟩⟩

theorem coarse_open (c : Criterion) : Open (baseline False) c target :=
  ⟨True.intro,
    ⟨one, ⟨some false, True.intro, fun _ h => False.elim h, one_weak⟩, one_unique⟩,
    ⟨two, ⟨some false, True.intro, fun _ h => False.elim h, two_weak⟩, two_not_unique⟩⟩

theorem fine_positive : Positive (baseline True) (some true) target := by
  refine ⟨True.intro, ?_⟩
  rintro m ⟨d, _, he, hm⟩
  have hd : (some true : Criterion) = d := (he (some true) True.intro).mp rfl
  subst d
  exact with_perfections_entails_unique (Fin 4) m hm

theorem fine_negative : Positive (baseline True) none (fun m => ¬ target m) := by
  refine ⟨True.intro, ?_⟩
  rintro m ⟨d, _, he, hm⟩
  have hd : (none : Criterion) = d := (he none True.intro).mp rfl
  subst d
  exact (sat_neg m unique).mp (rival_entails_negative (Fin 4) m hm)

theorem fine_both_possible :
    Possible (baseline True) target ∧ Possible (baseline True) (fun m => ¬ target m) :=
  ⟨⟨some true, fine_positive⟩, ⟨none, fine_negative⟩⟩

theorem coarse_neither_possible :
    ¬ Possible (baseline False) target ∧ ¬ Possible (baseline False) (fun m => ¬ target m) := by
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨m, hm, hn⟩ := (coarse_open c).2.2
    exact hn (hc.2 m hm)
  · rintro ⟨c, hc⟩
    obtain ⟨m, hm, hp⟩ := (coarse_open c).2.1
    exact hc.2 m hm hp

theorem neither_robust (active : Prop) :
    ¬ Robust (baseline active) target ∧ ¬ Robust (baseline active) (fun m => ¬ target m) := by
  constructor
  · intro h
    obtain ⟨m, hm, hn⟩ := (weak_open active).2.2
    exact hn ((h.2 (some false) True.intro).2 m hm)
  · intro h
    obtain ⟨m, hm, hp⟩ := (weak_open active).2.1
    exact (h.2 (some false) True.intro).2 m hm hp

end OIT.AquinasFOLExpanded

#print axioms OIT.AquinasFOLExpanded.plural_exact
#print axioms OIT.AquinasFOLExpanded.plural_implies_not_unique
#print axioms OIT.AquinasFOLExpanded.not_unique_implies_plural
#print axioms OIT.AquinasFOLExpanded.plural_exact_negation
#print axioms OIT.AquinasFOLExpanded.one_weak
#print axioms OIT.AquinasFOLExpanded.two_weak
#print axioms OIT.AquinasFOLExpanded.two_rival
#print axioms OIT.AquinasFOLExpanded.rival_entails_negative
#print axioms OIT.AquinasFOLExpanded.natOne_domain_infinite_witness
#print axioms OIT.AquinasFOLExpanded.natTwo_domain_infinite_witness
#print axioms OIT.AquinasFOLExpanded.natOne_weak
#print axioms OIT.AquinasFOLExpanded.natTwo_weak
#print axioms OIT.AquinasFOLExpanded.natOne_unique
#print axioms OIT.AquinasFOLExpanded.natTwo_plural
#print axioms OIT.AquinasFOLExpanded.nat_both_polarities
#print axioms OIT.AquinasFOLExpanded.nat_complete_live
#print axioms OIT.AquinasFOLExpanded.nat_rival_live
#print axioms OIT.AquinasFOLExpanded.live
#print axioms OIT.AquinasFOLExpanded.weak_open
#print axioms OIT.AquinasFOLExpanded.coarse_open
#print axioms OIT.AquinasFOLExpanded.fine_positive
#print axioms OIT.AquinasFOLExpanded.fine_negative
#print axioms OIT.AquinasFOLExpanded.fine_both_possible
#print axioms OIT.AquinasFOLExpanded.coarse_neither_possible
#print axioms OIT.AquinasFOLExpanded.neither_robust


/-! Fifth cycle: exact incidence certificates.
A finite list of rows is sufficient only if it covers EVERY bad criterion
and its bits correctly encode distinction on the declared observation pool.
This replaces the assumption of the final Covers/Positive equivalence by
local, auditable obligations. Arbitrary semantic Bad need not be decidable.
-/
namespace OIT.IncidenceCompleteness

open OIT.UnifiedFramework
open OIT.ObservationSelection
open OIT.ObservationOptimization (Optimal)
open OIT.FiniteObservationAlgorithm (Covers solve certified_transfer)

variable {C I W : Type}

theorem exact_from_rows (b : Baseline C I W) (c : C) (q : W → Prop)
    (rows : Finset C) (hit : C → I → Bool) (pool s : Finset I)
    (hc : b.admit c)
    (hr : ∀ d, d ∈ rows ↔ Bad b q d)
    (hi : ∀ d, d ∈ rows → ∀ i, i ∈ pool →
      (hit d i = true ↔ Distinguishes b i c d))
    (hs : s ⊆ pool) :
    Covers rows hit s ↔ Positive (withObs b s) c q := by
  rw [positive_iff_hits]
  constructor
  · intro h
    refine ⟨hc, ?_⟩
    intro d hd
    have hrow := (hr d).mpr hd
    obtain ⟨i, hmem, hbit⟩ := h d hrow
    exact ⟨i, hmem, (hi d hrow i (hs hmem)).mp hbit⟩
  · rintro ⟨_, h⟩ d hd
    obtain ⟨i, hmem, hdist⟩ := h d ((hr d).mp hd)
    exact ⟨i, hmem, (hi d hd i (hs hmem)).mpr hdist⟩

theorem optimal_from_rows (b : Baseline C I W) (c : C) (q : W → Prop)
    (rows : Finset C) (hit : C → I → Bool) (pool s : Finset I)
    (hc : b.admit c)
    (hr : ∀ d, d ∈ rows ↔ Bad b q d)
    (hi : ∀ d, d ∈ rows → ∀ i, i ∈ pool →
      (hit d i = true ↔ Distinguishes b i c d)) :
    s ∈ solve rows hit pool ↔
      Optimal (fun t => Positive (withObs b t) c q) pool s :=
  certified_transfer b c q rows hit pool s
    (fun t ht => exact_from_rows b c q rows hit pool t hc hr hi ht)

-- Construct complete rows from an exhaustive finite criterion domain and
-- a certified Bad decision procedure. This is not a general FOL solver.
def exactRows [Fintype C] (b : Baseline C I W) (q : W → Prop)
    [DecidablePred (Bad b q)] : Finset C :=
  Finset.univ.filter (Bad b q)

theorem mem_exactRows [Fintype C] (b : Baseline C I W) (q : W → Prop)
    [DecidablePred (Bad b q)] (d : C) :
    d ∈ exactRows b q ↔ Bad b q d := by
  simp [exactRows]

def exactHit (b : Baseline C I W) (c : C)
    [DecidableRel (fun d i => Distinguishes b i c d)] (d : C) (i : I) : Bool :=
  decide (Distinguishes b i c d)

theorem exactHit_correct (b : Baseline C I W) (c : C)
    [DecidableRel (fun d i => Distinguishes b i c d)] (d : C) (i : I) :
    exactHit b c d i = true ↔ Distinguishes b i c d := by
  simp [exactHit]

namespace Example

open OIT.ObservationSelection.Example

def rows : Finset (Fin 3) := {1, 2}
def hit (d i : Fin 3) : Bool := decide (i = 0 ∨ i = d)

theorem rows_complete (d : Fin 3) :
    d ∈ rows ↔ Bad baseline target d := by
  rw [bad_exact]
  fin_cases d <;> decide

theorem bits_exact (d : Fin 3) (hd : d ∈ rows)
    (i : Fin 3) :
    hit d i = true ↔ Distinguishes baseline i 0 d := by
  have hn := (bad_exact d).mp ((rows_complete d).mp hd)
  rw [distinguishes_exact i d hn]
  simp [hit]

-- Every subset of the observation pool is now connected to actual
-- semantic positivity; no final equivalence is taken as an assumption.
theorem semantic_table_exact (s : Finset (Fin 3)) :
    Covers rows hit s ↔ Positive (withObs baseline s) 0 target :=
  exact_from_rows baseline 0 target rows hit Finset.univ s True.intro
    rows_complete (fun d hd i _ => bits_exact d hd i)
    (fun i _ => Finset.mem_univ i)

theorem semantic_optimum_exact (s : Finset (Fin 3)) :
    s ∈ solve rows hit Finset.univ ↔
      Optimal (fun t => Positive (withObs baseline t) 0 target)
        Finset.univ s :=
  optimal_from_rows baseline 0 target rows hit Finset.univ s True.intro
    rows_complete (fun d hd i _ => bits_exact d hd i)

end Example
end OIT.IncidenceCompleteness

#print axioms OIT.IncidenceCompleteness.exact_from_rows
#print axioms OIT.IncidenceCompleteness.optimal_from_rows
#print axioms OIT.IncidenceCompleteness.mem_exactRows
#print axioms OIT.IncidenceCompleteness.exactHit_correct
#print axioms OIT.IncidenceCompleteness.Example.rows_complete
#print axioms OIT.IncidenceCompleteness.Example.bits_exact
#print axioms OIT.IncidenceCompleteness.Example.semantic_table_exact
#print axioms OIT.IncidenceCompleteness.Example.semantic_optimum_exact
