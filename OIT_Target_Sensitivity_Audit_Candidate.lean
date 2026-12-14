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
