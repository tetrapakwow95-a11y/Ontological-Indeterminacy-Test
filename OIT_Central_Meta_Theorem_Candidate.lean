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
#eval Lean.versionString
