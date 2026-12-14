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
