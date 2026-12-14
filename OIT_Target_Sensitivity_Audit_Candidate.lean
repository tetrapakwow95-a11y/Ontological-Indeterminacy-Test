import Mathlib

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

#print axioms OIT.TargetSensitivity.positive_transfer
#print axioms OIT.TargetSensitivity.negative_transfer
#print axioms OIT.TargetSensitivity.trichotomy
#print axioms OIT.TargetSensitivity.positive_negative_exclusive
#print axioms OIT.TargetSensitivity.open_exclusive
#print axioms OIT.TargetSensitivity.six_transitions
#print axioms OIT.TargetSensitivity.negative_witness_split
#print axioms OIT.TargetSensitivity.positive_witness_split
#print axioms OIT.TargetSensitivity.positive_loss_exact
#print axioms OIT.TargetSensitivity.weakening_preserves_separation_exact
#print axioms OIT.TargetSensitivity.weakening_creates_separation_exact
#print axioms OIT.TargetSensitivity.weakening_erases_separation_exact
#print axioms OIT.TargetSensitivity.example_weaker
#print axioms OIT.TargetSensitivity.all_six_realizable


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

#print axioms OIT.TargetSensitivity.weaker_refl
#print axioms OIT.TargetSensitivity.weaker_trans
#print axioms OIT.TargetSensitivity.equivalent_pointwise
#print axioms OIT.TargetSensitivity.class_le_exact
#print axioms OIT.TargetSensitivity.class_eq_exact
#print axioms OIT.TargetSensitivity.class_surjective
#print axioms OIT.TargetSensitivity.class_strict_exact
#print axioms OIT.TargetSensitivity.not_weaker_exact
#print axioms OIT.TargetSensitivity.strict_certificate
#print axioms OIT.TargetSensitivity.incomparable_certificate
#print axioms OIT.TargetSensitivity.four_comparisons
#print axioms OIT.TargetSensitivity.equivalent_verdicts
#print axioms OIT.TargetSensitivity.refinement_profile_exact
#print axioms OIT.TargetSensitivity.weaker_restrict
#print axioms OIT.TargetSensitivity.strict_collapse_exact
#print axioms OIT.TargetSensitivity.strict_same_open_example
#print axioms OIT.TargetSensitivity.incomparable_same_open_example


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

#print axioms OIT.TargetSensitivity.mismatch_exact
#print axioms OIT.TargetSensitivity.bridge_weakest_exact
#print axioms OIT.TargetSensitivity.bridge_live_exists
#print axioms OIT.TargetSensitivity.refine_antitone
#print axioms OIT.TargetSensitivity.support_exact_cover
#print axioms OIT.TargetSensitivity.support_transfer_if_live
#print axioms OIT.TargetSensitivity.minimal_equiv_exists
#print axioms OIT.TargetSensitivity.minimal_equiv_countermodels
#print axioms OIT.TargetSensitivity.minimal_private_witness
#print axioms OIT.TargetSensitivity.private_witnesses_minimal
#print axioms OIT.TargetSensitivity.alternative_live_supports
#print axioms OIT.TargetSensitivity.alternative_empty_fails
#print axioms OIT.TargetSensitivity.nontrivial_symmetric
#print axioms OIT.TargetSensitivity.nontrivial_alternatives_fail
