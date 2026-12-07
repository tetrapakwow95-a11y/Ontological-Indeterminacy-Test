import Mathlib

/-!
OIT — Evidence Selection Audit.
A fixed observation library is distinguished from a chosen subfamily.
All quantification over observations, claims and policies is metatheoretic.
Target recoverability is semantic, not by itself a diagnosis of circularity.
No epistemic independence of the observation library is assumed.
-/
namespace OIT.EvidenceSelectionAudit

abbrev Claim (W : Type) := W → Prop
abbrev Library (W I : Type) := I → W → Prop

def Agree {W I : Type} (e : Library W I) (a : I → Prop) (x y : W) : Prop :=
  ∀ i, a i → (e i x ↔ e i y)

def Stable {W I : Type} (e : Library W I) (a : I → Prop)
    (g q : Claim W) : Prop :=
  ∀ x y, g x → g y → Agree e a x y → (q x ↔ q y)

def Separates {W I : Type} (e : Library W I) (a : I → Prop)
    (g q : Claim W) : Prop :=
  ∀ x y, g x → g y → q x → ¬ q y → ∃ i, a i ∧ ¬ (e i x ↔ e i y)

def Live {W : Type} (g : Claim W) : Prop := ∃ x, g x
def Entails {W : Type} (g q : Claim W) : Prop := ∀ x, g x → q x
def Indeterminate {W : Type} (g q : Claim W) : Prop :=
  (∃ x, g x ∧ q x) ∧ (∃ x, g x ∧ ¬ q x)

def Fiber {W I : Type} (e : Library W I) (a : I → Prop)
    (g : Claim W) (x : W) : Claim W :=
  fun y => g y ∧ Agree e a x y

def Pure {W I : Type} (e : Library W I) (a : I → Prop)
    (g q : Claim W) (x : W) : Prop :=
  g x ∧ Entails (Fiber e a g x) q

def Neutral {W I : Type} (e : Library W I) (a : I → Prop)
    (g s : Claim W) : Prop :=
  ∀ x y, g x → g y → Agree e a x y → s x → s y

def Selection {W I : Type} (e : Library W I) (a : I → Prop)
    (g q s : Claim W) : Prop :=
  Live s ∧ Entails s g ∧ Neutral e a g s ∧ Entails s q

theorem agree_refl {W I : Type} (e : Library W I) (a : I → Prop) (x : W) :
    Agree e a x x := fun _ _ => Iff.rfl

theorem agree_symm {W I : Type} (e : Library W I) (a : I → Prop)
    (x y : W) (h : Agree e a x y) : Agree e a y x :=
  fun i hi => (h i hi).symm

theorem agree_trans {W I : Type} (e : Library W I) (a : I → Prop)
    (x y z : W) (h : Agree e a x y) (k : Agree e a y z) :
    Agree e a x z := fun i hi => (h i hi).trans (k i hi)

theorem more_observations {W I : Type} (e : Library W I) (a b : I → Prop)
    (h : ∀ i, a i → b i) (x y : W) :
    Agree e b x y → Agree e a x y :=
  fun hb i hi => hb i (h i hi)

theorem stable_monotone {W I : Type} (e : Library W I) (a b : I → Prop)
    (g q : Claim W) (h : ∀ i, a i → b i)
    (hs : Stable e a g q) : Stable e b g q :=
  fun x y hx hy hxy => hs x y hx hy (more_observations e a b h x y hxy)

theorem neutral_monotone {W I : Type} (e : Library W I) (a b : I → Prop)
    (g s : Claim W) (h : ∀ i, a i → b i)
    (hs : Neutral e a g s) : Neutral e b g s :=
  fun x y hx hy hxy hsx => hs x y hx hy (more_observations e a b h x y hxy) hsx

theorem selection_monotone {W I : Type} (e : Library W I) (a b : I → Prop)
    (g q s : Claim W) (h : ∀ i, a i → b i)
    (hs : Selection e a g q s) : Selection e b g q s :=
  ⟨hs.1, hs.2.1, neutral_monotone e a b g s h hs.2.2.1, hs.2.2.2⟩

theorem exact_separation {W I : Type} (e : Library W I) (a : I → Prop)
    (g q : Claim W) : Stable e a g q ↔ Separates e a g q := by
  classical
  constructor
  · intro h x y hx hy hqx hnqy
    by_contra hn
    have ha : Agree e a x y := by
      intro i hi
      by_contra hne
      exact hn ⟨i, hi, hne⟩
    exact hnqy ((h x y hx hy ha).mp hqx)
  · intro h x y hx hy ha
    constructor
    · intro hqx
      by_contra hnqy
      obtain ⟨i, hi, hn⟩ := h x y hx hy hqx hnqy
      exact hn (ha i hi)
    · intro hqy
      by_contra hnqx
      obtain ⟨i, hi, hn⟩ := h y x hy hx hqy hnqx
      exact hn ((ha i hi).symm)

theorem exact_fiber_selection {W I : Type} (e : Library W I) (a : I → Prop)
    (g q : Claim W) :
    (∃ s : Claim W, Selection e a g q s) ↔ ∃ x, Pure e a g q x := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨x, hx⟩ := hs.1
    have hg := hs.2.1 x hx
    refine ⟨x, hg, ?_⟩
    intro y hy
    exact hs.2.2.2 y (hs.2.2.1 x y hg hy.1 hy.2 hx)
  · rintro ⟨x, hx⟩
    refine ⟨Fiber e a g x, ⟨⟨x, hx.1, agree_refl e a x⟩, ?_, ?_, hx.2⟩⟩
    · exact fun _ h => h.1
    · intro y z _ hz hyz hy
      exact ⟨hz, agree_trans e a x y z hy.2 hyz⟩

theorem stable_positive_selection {W I : Type} (e : Library W I) (a : I → Prop)
    (g q : Claim W) (hs : Stable e a g q) (hl : ∃ x, g x ∧ q x) :
    Selection e a g q (fun x => g x ∧ q x) :=
  ⟨hl, fun _ h => h.1, fun x y hx hy hxy h =>
    ⟨hy, (hs x y hx hy hxy).mp h.2⟩, fun _ h => h.2⟩

theorem mixed_fibers_block {W I : Type} (e : Library W I) (a : I → Prop)
    (g q : Claim W) (hm : ∀ x, g x → ∃ y, g y ∧ Agree e a x y ∧ ¬ q y) :
    ¬ ∃ s : Claim W, Selection e a g q s := by
  intro h
  obtain ⟨x, hx⟩ := (exact_fiber_selection e a g q).mp h
  obtain ⟨y, hy, hxy, hn⟩ := hm x hx.1
  exact hn (hx.2 y ⟨hy, hxy⟩)

theorem empty_agreement {W I : Type} (e : Library W I) (x y : W) :
    Agree e (fun _ => False) x y := fun _ hi => False.elim hi

theorem empty_selection_iff {W I : Type} (e : Library W I) (g q : Claim W) :
    (∃ s : Claim W, Selection e (fun _ => False) g q s) ↔
      Live g ∧ Entails g q := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (exact_fiber_selection e (fun _ => False) g q).mp h
    exact ⟨⟨x, hx.1⟩, fun y hy => hx.2 y ⟨hy, empty_agreement e x y⟩⟩
  · intro h
    exact ⟨g, h.1, fun _ h => h, fun _ _ _ hy _ _ => hy, h.2⟩

theorem target_encoded {W I : Type} (e : Library W I) (a : I → Prop)
    (g q : Claim W) (i : I) (hi : a i) (he : ∀ x, g x → (e i x ↔ q x)) :
    Stable e a g q :=
  fun x y hx hy hxy => (he x hx).symm.trans ((hxy i hi).trans (he y hy))

theorem encoded_selection_not_entailment {W I : Type}
    (e : Library W I) (a : I → Prop) (g q : Claim W)
    (i : I) (hi : a i) (he : ∀ x, g x → (e i x ↔ q x))
    (hopen : Indeterminate g q) :
    (∃ s : Claim W, Selection e a g q s) ∧ ¬ Entails g q := by
  refine ⟨⟨_, stable_positive_selection e a g q (target_encoded e a g q i hi he) hopen.1⟩, ?_⟩
  intro h
  obtain ⟨x, hx, hn⟩ := hopen.2
  exact hn (h x hx)

theorem redundant_observations {W I : Type} (e : Library W I) (a b : I → Prop)
    (h : ∀ j, b j → ∀ x y, Agree e a x y → (e j x ↔ e j y)) :
    ∀ x y, Agree e a x y → Agree e b x y :=
  fun x y hxy j hj => h j hj x y hxy

theorem redundant_addition {W I : Type} (e : Library W I) (a b : I → Prop)
    (h : ∀ j, b j → ∀ x y, Agree e a x y → (e j x ↔ e j y)) :
    ∀ x y, Agree e a x y ↔ Agree e (fun i => a i ∨ b i) x y := by
  intro x y
  constructor
  · intro ha i hi
    rcases hi with hi | hi
    · exact ha i hi
    · exact h i hi x y ha
  · intro hab i hi
    exact hab i (Or.inl hi)

-- Same library, same base, same target. Only chosen observations differ.
abbrev World := Bool × Bool
def E : Library World Bool := fun i x => if i then x.2 = true else x.1 = true
def G : Claim World := fun _ => True
def Q : Claim World := fun x => x.2 = true
def FirstOnly (i : Bool) : Prop := i = false
def SecondOnly (i : Bool) : Prop := i = true

theorem base_open : Indeterminate G Q :=
  ⟨⟨(true,true), True.intro, rfl⟩,
    ⟨(true,false), True.intro, by change (false : Bool) ≠ true; decide⟩⟩

theorem first_agreement (x : World) : Agree E FirstOnly x (x.1,false) := by
  intro i hi
  change i = false at hi
  subst i
  simp [E]

theorem first_mixed : ∀ x, G x → ∃ y, G y ∧ Agree E FirstOnly x y ∧ ¬ Q y := by
  intro x _
  exact ⟨(x.1,false), True.intro, first_agreement x,
    by change (false : Bool) ≠ true; decide⟩

theorem first_blocks : ¬ ∃ s : Claim World, Selection E FirstOnly G Q s :=
  mixed_fibers_block E FirstOnly G Q first_mixed

theorem second_stable : Stable E SecondOnly G Q :=
  target_encoded E SecondOnly G Q true rfl (fun x _ => by simp [E, Q])

theorem second_selects : ∃ s : Claim World, Selection E SecondOnly G Q s :=
  ⟨_, stable_positive_selection E SecondOnly G Q second_stable base_open.1⟩

theorem fixed_library_policy_gap :
    (¬ ∃ s : Claim World, Selection E FirstOnly G Q s) ∧
      (∃ s : Claim World, Selection E SecondOnly G Q s) ∧ Indeterminate G Q :=
  ⟨first_blocks, second_selects, base_open⟩

-- Each observation is individually compatible with both truth values of
-- the target, yet the pair jointly recovers the target.
def ParityTarget (x : World) : Prop := x.1 = x.2

theorem neither_observation_stable :
    ¬ Stable E FirstOnly G ParityTarget ∧ ¬ Stable E SecondOnly G ParityTarget := by
  constructor
  · intro h
    have ha : Agree E FirstOnly (true,true) (true,false) := first_agreement (true,true)
    have hh := (h (true,true) (true,false) True.intro True.intro ha).mp rfl
    change true = false at hh
    cases hh
  · intro h
    have ha : Agree E SecondOnly (true,true) (false,true) := by
      intro i hi
      change i = true at hi
      subst i
      simp [E]
    have hh := (h (true,true) (false,true) True.intro True.intro ha).mp rfl
    change false = true at hh
    cases hh

theorem bool_eq_of_true_iff (a b : Bool) (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

theorem joint_stable : Stable E (fun _ => True) G ParityTarget := by
  intro x y _ _ h
  have h1 : x.1 = true ↔ y.1 = true := by
    simpa [E] using h false True.intro
  have h2 : x.2 = true ↔ y.2 = true := by
    simpa [E] using h true True.intro
  have hx := bool_eq_of_true_iff x.1 y.1 h1
  have hy := bool_eq_of_true_iff x.2 y.2 h2
  change (x.1 = x.2) ↔ (y.1 = y.2)
  rw [hx, hy]

theorem individual_not_joint_independence :
    (¬ Stable E FirstOnly G ParityTarget ∧ ¬ Stable E SecondOnly G ParityTarget) ∧
      Stable E (fun _ => True) G ParityTarget :=
  ⟨neither_observation_stable, joint_stable⟩

end OIT.EvidenceSelectionAudit

#print axioms OIT.EvidenceSelectionAudit.agree_refl
#print axioms OIT.EvidenceSelectionAudit.agree_symm
#print axioms OIT.EvidenceSelectionAudit.agree_trans
#print axioms OIT.EvidenceSelectionAudit.more_observations
#print axioms OIT.EvidenceSelectionAudit.stable_monotone
#print axioms OIT.EvidenceSelectionAudit.neutral_monotone
#print axioms OIT.EvidenceSelectionAudit.selection_monotone
#print axioms OIT.EvidenceSelectionAudit.exact_separation
#print axioms OIT.EvidenceSelectionAudit.exact_fiber_selection
#print axioms OIT.EvidenceSelectionAudit.stable_positive_selection
#print axioms OIT.EvidenceSelectionAudit.mixed_fibers_block
#print axioms OIT.EvidenceSelectionAudit.empty_agreement
#print axioms OIT.EvidenceSelectionAudit.empty_selection_iff
#print axioms OIT.EvidenceSelectionAudit.target_encoded
#print axioms OIT.EvidenceSelectionAudit.encoded_selection_not_entailment
#print axioms OIT.EvidenceSelectionAudit.redundant_observations
#print axioms OIT.EvidenceSelectionAudit.redundant_addition
#print axioms OIT.EvidenceSelectionAudit.base_open
#print axioms OIT.EvidenceSelectionAudit.first_agreement
#print axioms OIT.EvidenceSelectionAudit.first_mixed
#print axioms OIT.EvidenceSelectionAudit.first_blocks
#print axioms OIT.EvidenceSelectionAudit.second_stable
#print axioms OIT.EvidenceSelectionAudit.second_selects
#print axioms OIT.EvidenceSelectionAudit.fixed_library_policy_gap
#print axioms OIT.EvidenceSelectionAudit.neither_observation_stable
#print axioms OIT.EvidenceSelectionAudit.bool_eq_of_true_iff
#print axioms OIT.EvidenceSelectionAudit.joint_stable
#print axioms OIT.EvidenceSelectionAudit.individual_not_joint_independence
#eval Lean.versionString
