import Mathlib

/-!
OIT — Comparative Neutrality Audit (candidate).

A comparison is a total preorder on semantic claims, weakly monotone
under reverse entailment. These are explicit normative conditions,
not a complete theory of explanatory value.

Neutrality requires invariance under each bijection of interpretations
that preserves the designated evidence. It is joint invariance of the
comparison, not independent invariance of each candidate. The
swap obstruction also holds for any designated subgroup containing
the relevant swap. A mere exchange of names does not establish such
a symmetry in an actual metaphysical dispute.

The nonuniqueness examples are deliberately abstract. The second
comparison uses the complement of the evidence, illustrating what
these weak axioms permit, not recommending it as an epistemic rule.
All quantification over claims and interpretations is metatheoretic.
-/
namespace OIT.ComparativeNeutralityAudit

abbrev Claim (W : Type) := W → Prop

def Entails {W : Type} (p q : Claim W) : Prop :=
  ∀ w, p w → q w

def Equivalent {W : Type} (p q : Claim W) : Prop :=
  ∀ w, p w ↔ q w

def Sat {W : Type} (p : Claim W) : Prop := ∃ w, p w

def Pull {W : Type} (s : W ≃ W) (p : Claim W) : Claim W :=
  fun w => p (s w)

def Preserves {W : Type} (e : Claim W) (s : W ≃ W) : Prop :=
  Pull s e = e

def Complement {W : Type} (p : Claim W) : Claim W :=
  fun w => ¬ p w

structure Comparison (W : Type) where
  le : Claim W → Claim W → Prop
  refl : ∀ p, le p p
  trans : ∀ p q r, le p q → le q r → le p r
  total : ∀ p q, le p q ∨ le q p
  mono : ∀ p q, Entails q p → le p q

def Strict {W : Type} (c : Comparison W) (p q : Claim W) : Prop :=
  c.le p q ∧ ¬ c.le q p

def Tie {W : Type} (c : Comparison W) (p q : Claim W) : Prop :=
  c.le p q ∧ c.le q p

def Neutral {W : Type} (e : Claim W) (c : Comparison W) : Prop :=
  ∀ s : W ≃ W, Preserves e s → ∀ p q,
    c.le (Pull s p) (Pull s q) ↔ c.le p q

def Swaps {W : Type} (s : W ≃ W) (p q : Claim W) : Prop :=
  Pull s p = q ∧ Pull s q = p

theorem entailment_transport {W : Type} (s : W ≃ W) (p q : Claim W) :
    Entails (Pull s p) (Pull s q) ↔ Entails p q := by
  constructor
  · intro h w hw
    have he : p (s (s.symm w)) := by simpa using hw
    have hq := h (s.symm w) he
    change q (s (s.symm w)) at hq
    simpa using hq
  · intro h w hw
    exact h (s w) hw

theorem satisfiability_transport {W : Type} (s : W ≃ W) (p : Claim W) :
    Sat (Pull s p) ↔ Sat p := by
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨s w, hw⟩
  · rintro ⟨w, hw⟩
    refine ⟨s.symm w, ?_⟩
    change p (s (s.symm w))
    simpa using hw

theorem equivalent_claims_tie {W : Type} (c : Comparison W)
    (p q : Claim W) (h : Equivalent p q) : Tie c p q :=
  ⟨c.mono p q (fun w hw => (h w).mpr hw),
    c.mono q p (fun w hw => (h w).mp hw)⟩

theorem tie_no_strict {W : Type} (c : Comparison W)
    (p q : Claim W) (h : Tie c p q) :
    ¬ Strict c p q ∧ ¬ Strict c q p :=
  ⟨fun hs => hs.2 h.2, fun hs => hs.2 h.1⟩

theorem tie_trans {W : Type} (c : Comparison W) (p q r : Claim W)
    (h : Tie c p q) (k : Tie c q r) : Tie c p r :=
  ⟨c.trans p q r h.1 k.1, c.trans r q p k.2 h.2⟩

-- No numerical score is assumed.
theorem swap_comparison_iff {W : Type} (c : Comparison W)
    (e p q : Claim W) (s : W ≃ W)
    (hn : Neutral e c) (he : Preserves e s) (hs : Swaps s p q) :
    c.le p q ↔ c.le q p := by
  have h := hn s he p q
  rw [hs.1, hs.2] at h
  exact h.symm

theorem neutral_swap_tie {W : Type} (c : Comparison W)
    (e p q : Claim W) (s : W ≃ W)
    (hn : Neutral e c) (he : Preserves e s) (hs : Swaps s p q) :
    Tie c p q := by
  have h := swap_comparison_iff c e p q s hn he hs
  rcases c.total p q with hp | hq
  · exact ⟨hp, h.mp hp⟩
  · exact ⟨h.mpr hq, hq⟩

theorem neutral_swap_no_strict {W : Type} (c : Comparison W)
    (e p q : Claim W) (s : W ≃ W)
    (hn : Neutral e c) (he : Preserves e s) (hs : Swaps s p q) :
    ¬ Strict c p q ∧ ¬ Strict c q p :=
  tie_no_strict c p q (neutral_swap_tie c e p q s hn he hs)

-- If a strict ranking is made under a genuine evidence-preserving swap,
-- at least the stipulated neutrality axiom must fail.
theorem strict_swap_breaks_neutrality {W : Type} (c : Comparison W)
    (e p q : Claim W) (s : W ≃ W)
    (he : Preserves e s) (hs : Swaps s p q) (hp : Strict c p q) :
    ¬ Neutral e c :=
  fun hn => (neutral_swap_no_strict c e p q s hn he hs).1 hp

theorem support_invariant {W : Type} (e p : Claim W) (s : W ≃ W)
    (he : Preserves e s) :
    Entails e (Pull s p) ↔ Entails e p := by
  have h := entailment_transport s e p
  change Pull s e = e at he
  rw [he] at h
  exact h

theorem complement_preserved {W : Type} (e : Claim W) (s : W ≃ W)
    (he : Preserves e s) : Preserves (Complement e) s := by
  change Pull s (Complement e) = Complement e
  funext w
  apply propext
  change (¬ e (s w)) ↔ ¬ e w
  have h : e (s w) = e w := congrFun he w
  rw [h]

theorem swap_support_iff {W : Type} (e p q : Claim W) (s : W ≃ W)
    (he : Preserves e s) (hs : Swaps s p q) :
    Entails e p ↔ Entails e q := by
  have h := support_invariant e p s he
  rw [hs.1] at h
  exact h.symm

-- A generic scalar comparison. A monotone scalar is not asserted to
-- be an objective measure of explanation.
def scoreOrder {W : Type} (f : Claim W → Nat)
    (hf : ∀ p q, Entails q p → f p ≤ f q) : Comparison W where
  le p q := f p ≤ f q
  refl _ := Nat.le_refl _
  trans _ _ _ h k := Nat.le_trans h k
  total p q := Nat.le_total (f p) (f q)
  mono := hf

theorem score_neutral {W : Type} (e : Claim W) (f : Claim W → Nat)
    (hf : ∀ p q, Entails q p → f p ≤ f q)
    (hi : ∀ s : W ≃ W, Preserves e s → ∀ p, f (Pull s p) = f p) :
    Neutral e (scoreOrder f hf) := by
  intro s hs p q
  change f (Pull s p) ≤ f (Pull s q) ↔ f p ≤ f q
  rw [hi s hs p, hi s hs q]

noncomputable def Cost {W : Type} (e p : Claim W) : Nat := by
  classical
  exact if Entails e p then 0 else 1

theorem cost_supported {W : Type} (e p : Claim W) (h : Entails e p) :
    Cost e p = 0 := by
  classical
  simp [Cost, h]

theorem cost_unsupported {W : Type} (e p : Claim W) (h : ¬ Entails e p) :
    Cost e p = 1 := by
  classical
  simp [Cost, h]

theorem cost_mono {W : Type} (e p q : Claim W)
    (h : Entails q p) : Cost e p ≤ Cost e q := by
  classical
  by_cases hq : Entails e q
  · have hp : Entails e p := fun w hw => h w (hq w hw)
    rw [cost_supported e p hp, cost_supported e q hq]
  · rw [cost_unsupported e q hq]
    by_cases hp : Entails e p
    · rw [cost_supported e p hp]
      decide
    · rw [cost_unsupported e p hp]

theorem cost_invariant {W : Type} (e : Claim W) (s : W ≃ W)
    (he : Preserves e s) (p : Claim W) :
    Cost e (Pull s p) = Cost e p := by
  classical
  have h := support_invariant e p s he
  by_cases hp : Entails e p
  · rw [cost_supported e _ (h.mpr hp), cost_supported e p hp]
  · rw [cost_unsupported e _ (fun hx => hp (h.mp hx)),
      cost_unsupported e p hp]

noncomputable def EvidenceOrder {W : Type} (e : Claim W) : Comparison W :=
  scoreOrder (Cost e) (cost_mono e)

noncomputable def ComplementOrder {W : Type} (e : Claim W) : Comparison W :=
  EvidenceOrder (Complement e)

theorem evidence_order_neutral {W : Type} (e : Claim W) :
    Neutral e (EvidenceOrder e) :=
  score_neutral e (Cost e) (cost_mono e) (fun s h p => cost_invariant e s h p)

theorem complement_order_neutral {W : Type} (e : Claim W) :
    Neutral e (ComplementOrder e) :=
  score_neutral e (Cost (Complement e)) (cost_mono (Complement e))
    (fun s h p => cost_invariant (Complement e) s (complement_preserved e s h) p)

-- Weighted combinations also satisfy the same neutrality conditions.
theorem weighted_cost_mono {W : Type} (e : Claim W) (a b : Nat)
    (p q : Claim W) (h : Entails q p) :
    a * Cost e p + b * Cost (Complement e) p ≤
      a * Cost e q + b * Cost (Complement e) q :=
  Nat.add_le_add (Nat.mul_le_mul_left a (cost_mono e p q h))
    (Nat.mul_le_mul_left b (cost_mono (Complement e) p q h))

noncomputable def WeightedOrder {W : Type} (e : Claim W) (a b : Nat) :
    Comparison W :=
  scoreOrder (fun p => a * Cost e p + b * Cost (Complement e) p)
    (weighted_cost_mono e a b)

theorem weighted_order_neutral {W : Type} (e : Claim W) (a b : Nat) :
    Neutral e (WeightedOrder e a b) := by
  apply score_neutral
  intro s h p
  rw [cost_invariant e s h p,
    cost_invariant (Complement e) s (complement_preserved e s h) p]

-- A concrete nontrivial evidence-preserving symmetry.
def Flip : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro x; cases x <;> rfl

def All (_ : Bool) : Prop := True
def Left (x : Bool) : Prop := x = false
def Right (x : Bool) : Prop := x = true

theorem flip_preserves_all : Preserves All Flip := rfl

theorem flip_swaps : Swaps Flip Left Right := by
  constructor
  · funext w
    apply propext
    cases w <;> simp [Pull, Flip, Left, Right]
  · funext w
    apply propext
    cases w <;> simp [Pull, Flip, Left, Right]

theorem left_right_incompatible : ¬ Sat (fun w => Left w ∧ Right w) := by
  rintro ⟨w, hl, hr⟩
  exact (by decide : (false : Bool) ≠ true) (hl.symm.trans hr)

theorem concrete_symmetric_tie (c : Comparison Bool) (h : Neutral All c) :
    Tie c Left Right :=
  neutral_swap_tie c All Left Right Flip h flip_preserves_all flip_swaps

-- A different evidence class distinguishes two candidates. Both have
-- models compatible with E. Neutrality still allows opposite rankings.
abbrev World := Bool × Bool
def E (w : World) : Prop := w.1 = true
def T (w : World) : Prop := w.1 = true
def N (w : World) : Prop := w.1 = false ∨ w.2 = true

theorem T_supported : Entails E T := fun _ h => h

theorem N_unsupported : ¬ Entails E N := by
  intro h
  have hn := h (true, false) rfl
  rcases hn with hn | hn
  · exact (by decide : (true : Bool) ≠ false) hn
  · exact (by decide : (false : Bool) ≠ true) hn

theorem N_complement_supported : Entails (Complement E) N := by
  intro w hw
  left
  cases h : w.1
  · rfl
  · exact (hw h).elim

theorem T_complement_unsupported : ¬ Entails (Complement E) T := by
  intro h
  have ht := h (false, false) (by decide : ¬ ((false : Bool) = true))
  exact (by decide : (false : Bool) ≠ true) ht

theorem both_compatible_with_evidence :
    Sat (fun w => E w ∧ T w) ∧ Sat (fun w => E w ∧ N w) :=
  ⟨⟨(true, true), rfl, rfl⟩, ⟨(true, true), rfl, Or.inr rfl⟩⟩

theorem evidence_strict : Strict (EvidenceOrder E) T N := by
  change Cost E T ≤ Cost E N ∧ ¬ Cost E N ≤ Cost E T
  rw [cost_supported E T T_supported, cost_unsupported E N N_unsupported]
  decide

theorem complement_strict : Strict (ComplementOrder E) N T := by
  change Cost (Complement E) N ≤ Cost (Complement E) T ∧
    ¬ Cost (Complement E) T ≤ Cost (Complement E) N
  rw [cost_supported (Complement E) N N_complement_supported,
    cost_unsupported (Complement E) T T_complement_unsupported]
  decide

theorem positive_weights_left : Strict (WeightedOrder E 2 1) T N := by
  change 2 * Cost E T + 1 * Cost (Complement E) T ≤
      2 * Cost E N + 1 * Cost (Complement E) N ∧
    ¬ (2 * Cost E N + 1 * Cost (Complement E) N ≤
      2 * Cost E T + 1 * Cost (Complement E) T)
  rw [cost_supported E T T_supported, cost_unsupported E N N_unsupported,
    cost_supported (Complement E) N N_complement_supported,
    cost_unsupported (Complement E) T T_complement_unsupported]
  decide

theorem positive_weights_right : Strict (WeightedOrder E 1 2) N T := by
  change 1 * Cost E N + 2 * Cost (Complement E) N ≤
      1 * Cost E T + 2 * Cost (Complement E) T ∧
    ¬ (1 * Cost E T + 2 * Cost (Complement E) T ≤
      1 * Cost E N + 2 * Cost (Complement E) N)
  rw [cost_supported E T T_supported, cost_unsupported E N N_unsupported,
    cost_supported (Complement E) N N_complement_supported,
    cost_unsupported (Complement E) T T_complement_unsupported]
  decide

theorem neutral_rankings_not_unique :
    (∃ c : Comparison World, Neutral E c ∧ Strict c T N) ∧
    (∃ c : Comparison World, Neutral E c ∧ Strict c N T) :=
  ⟨⟨WeightedOrder E 2 1, weighted_order_neutral E 2 1, positive_weights_left⟩,
    ⟨WeightedOrder E 1 2, weighted_order_neutral E 1 2, positive_weights_right⟩⟩

-- No evidence-preserving swap exists between these asymmetric candidates.
theorem asymmetric_no_swap :
    ¬ ∃ s : World ≃ World, Preserves E s ∧ Swaps s T N := by
  rintro ⟨s, he, hs⟩
  exact N_unsupported ((swap_support_iff E T N s he hs).mp T_supported)

end OIT.ComparativeNeutralityAudit

#print axioms OIT.ComparativeNeutralityAudit.entailment_transport
#print axioms OIT.ComparativeNeutralityAudit.satisfiability_transport
#print axioms OIT.ComparativeNeutralityAudit.equivalent_claims_tie
#print axioms OIT.ComparativeNeutralityAudit.tie_no_strict
#print axioms OIT.ComparativeNeutralityAudit.tie_trans
#print axioms OIT.ComparativeNeutralityAudit.swap_comparison_iff
#print axioms OIT.ComparativeNeutralityAudit.neutral_swap_tie
#print axioms OIT.ComparativeNeutralityAudit.neutral_swap_no_strict
#print axioms OIT.ComparativeNeutralityAudit.strict_swap_breaks_neutrality
#print axioms OIT.ComparativeNeutralityAudit.support_invariant
#print axioms OIT.ComparativeNeutralityAudit.complement_preserved
#print axioms OIT.ComparativeNeutralityAudit.swap_support_iff
#print axioms OIT.ComparativeNeutralityAudit.score_neutral
#print axioms OIT.ComparativeNeutralityAudit.cost_supported
#print axioms OIT.ComparativeNeutralityAudit.cost_unsupported
#print axioms OIT.ComparativeNeutralityAudit.cost_mono
#print axioms OIT.ComparativeNeutralityAudit.cost_invariant
#print axioms OIT.ComparativeNeutralityAudit.evidence_order_neutral
#print axioms OIT.ComparativeNeutralityAudit.complement_order_neutral
#print axioms OIT.ComparativeNeutralityAudit.weighted_cost_mono
#print axioms OIT.ComparativeNeutralityAudit.weighted_order_neutral
#print axioms OIT.ComparativeNeutralityAudit.flip_preserves_all
#print axioms OIT.ComparativeNeutralityAudit.flip_swaps
#print axioms OIT.ComparativeNeutralityAudit.left_right_incompatible
#print axioms OIT.ComparativeNeutralityAudit.concrete_symmetric_tie
#print axioms OIT.ComparativeNeutralityAudit.T_supported
#print axioms OIT.ComparativeNeutralityAudit.N_unsupported
#print axioms OIT.ComparativeNeutralityAudit.N_complement_supported
#print axioms OIT.ComparativeNeutralityAudit.T_complement_unsupported
#print axioms OIT.ComparativeNeutralityAudit.both_compatible_with_evidence
#print axioms OIT.ComparativeNeutralityAudit.evidence_strict
#print axioms OIT.ComparativeNeutralityAudit.complement_strict
#print axioms OIT.ComparativeNeutralityAudit.positive_weights_left
#print axioms OIT.ComparativeNeutralityAudit.positive_weights_right
#print axioms OIT.ComparativeNeutralityAudit.neutral_rankings_not_unique
#print axioms OIT.ComparativeNeutralityAudit.asymmetric_no_swap
#eval Lean.versionString
