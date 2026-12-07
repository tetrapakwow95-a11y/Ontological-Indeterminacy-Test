import Mathlib

/-!
OIT — Unfounded Sets and Warrant Families.
E1 is proved for a stipulated unary, monotone support relation inside W.
The equivalence does not independently justify that epistemic convention.
Family unanimity and hidden-history identifiability are separate issues.
-/
namespace OIT.UnfoundedSupport

inductive Reach {V : Type} (w e : V → Prop) (j : V → V → Prop) : V → Prop
  | seed (x : V) : w x → e x → Reach w e j x
  | step (x y : V) : Reach w e j x → w y → j x y → Reach w e j y

def Unfounded {V : Type} (w e : V → Prop) (j : V → V → Prop)
    (s : V → Prop) : Prop :=
  (∀ x, s x → w x ∧ ¬ e x) ∧
  (∀ x y, s x → w y → j y x → s y)

def NoUnfounded {V : Type} (w e : V → Prop) (j : V → V → Prop) : Prop :=
  ∀ s : V → Prop, Unfounded w e j s → ∀ x, ¬ s x

theorem reach_inside {V : Type} (w e : V → Prop) (j : V → V → Prop)
    (x : V) (h : Reach w e j x) : w x := by
  cases h with
  | seed _ hw _ => exact hw
  | step _ _ _ hw _ => exact hw

theorem reach_excludes_unfounded {V : Type} (w e : V → Prop)
    (j : V → V → Prop) (s : V → Prop) (hs : Unfounded w e j s)
    (x : V) (h : Reach w e j x) : ¬ s x := by
  induction h with
  | seed x _ he =>
    exact fun hx => (hs.1 x hx).2 he
  | step x y hx _ hj ih =>
    exact fun hy => ih (hs.2 y x hy (reach_inside w e j x hx) hj)

theorem complement_unfounded {V : Type} (w e : V → Prop)
    (j : V → V → Prop) :
    Unfounded w e j (fun x => w x ∧ ¬ Reach w e j x) := by
  constructor
  · intro x hx
    exact ⟨hx.1, fun he => hx.2 (Reach.seed x hx.1 he)⟩
  · intro x y hx hy hj
    exact ⟨hy, fun hr => hx.2 (Reach.step y x hr hx.1 hj)⟩

theorem no_unfounded_iff_reach {V : Type} (w e : V → Prop)
    (j : V → V → Prop) :
    NoUnfounded w e j ↔ ∀ x, w x → Reach w e j x := by
  classical
  constructor
  · intro h x hx
    by_contra hn
    exact h _ (complement_unfounded w e j) x ⟨hx, hn⟩
  · intro h s hs x hx
    exact reach_excludes_unfounded w e j s hs x (h x (hs.1 x hx).1) hx

theorem every_unfounded_in_complement {V : Type} (w e : V → Prop)
    (j : V → V → Prop) (s : V → Prop) (hs : Unfounded w e j s)
    (x : V) (hx : s x) : w x ∧ ¬ Reach w e j x :=
  ⟨(hs.1 x hx).1, fun hr => reach_excludes_unfounded w e j s hs x hr hx⟩

-- An infinite acyclic support regress is also unfounded.
def AllN (_ : Nat) : Prop := True
def NoE (_ : Nat) : Prop := False
def Up (x y : Nat) : Prop := x = y + 1

theorem infinite_support (y : Nat) : ∃ x, Up x y :=
  ⟨y + 1, rfl⟩

theorem infinite_no_self (x : Nat) : ¬ Up x x := by
  unfold Up
  omega

theorem infinite_unfounded : Unfounded AllN NoE Up AllN :=
  ⟨fun _ _ => ⟨True.intro, fun h => h⟩,
   fun _ _ _ _ _ => True.intro⟩

theorem infinite_not_reached (x : Nat) : ¬ Reach AllN NoE Up x :=
  fun h => reach_excludes_unfounded AllN NoE Up AllN infinite_unfounded x h True.intro

-- Empty support may fail the same unfounded-set condition.
def NoEdge (_ _ : Nat) : Prop := False

theorem isolated_unfounded : Unfounded AllN NoE NoEdge AllN :=
  ⟨fun _ _ => ⟨True.intro, fun h => h⟩,
   fun _ _ _ _ _ => True.intro⟩

-- Unanimity is an aggregator, not a warrant theory.
def Unanimous {K P T : Type} (a : K → Prop)
    (w : K → P → T → Prop) (p : P) (t : T) : Prop :=
  ∀ k, a k → w k p t

theorem empty_family {K P T : Type} (w : K → P → T → Prop)
    (p : P) (t : T) : Unanimous (fun _ => False) w p t :=
  fun _ h => False.elim h

theorem veto {K P T : Type} (a : K → Prop) (w : K → P → T → Prop)
    (k : K) (hk : a k) (p : P) (t : T) (hn : ¬ w k p t) :
    ¬ Unanimous a w p t :=
  fun h => hn (h k hk)

theorem family_antitone {K P T : Type} (a b : K → Prop)
    (w : K → P → T → Prop) (p : P) (t : T)
    (hab : ∀ k, a k → b k) (h : Unanimous b w p t) :
    Unanimous a w p t :=
  fun k hk => h k (hab k hk)

theorem family_symmetry {K P T : Type} (a : K → Prop)
    (w : K → P → T → Prop) (n : T → T) (p : P) (t : T)
    (h : ∀ k, a k → (w k p t ↔ w k p (n t))) :
    Unanimous a w p t ↔ Unanimous a w p (n t) :=
  ⟨fun hu k hk => (h k hk).mp (hu k hk),
   fun hu k hk => (h k hk).mpr (hu k hk)⟩

def AllK (_ : Unit) : Prop := True
def Asym (_ _ : Unit) (t : Bool) : Prop := t = true

theorem asymmetric_family :
    Unanimous AllK Asym () true ∧ ¬ Unanimous AllK Asym () false :=
  ⟨fun _ _ => rfl,
   fun h => (by decide : (false : Bool) ≠ true) (h () True.intro)⟩

-- Symmetry of each member is sufficient but not necessary.
def AllB (_ : Bool) : Prop := True
def Opposed (k : Bool) (_ : Unit) (t : Bool) : Prop := k = t

theorem opposed_member_asymmetric :
    Opposed true () true ∧ ¬ Opposed true () false :=
  ⟨rfl, by change (true : Bool) ≠ false; decide⟩

theorem opposed_family_rejects (t : Bool) :
    ¬ Unanimous AllB Opposed () t := by
  intro h
  cases t
  · have hh := h true True.intro
    exact (by decide : (true : Bool) ≠ false) hh
  · have hh := h false True.intro
    exact (by decide : (false : Bool) ≠ true) hh

theorem opposed_family_symmetric (t : Bool) :
    Unanimous AllB Opposed () t ↔ Unanimous AllB Opposed () (!t) :=
  ⟨fun h => False.elim (opposed_family_rejects t h),
   fun h => False.elim (opposed_family_rejects (!t) h)⟩

-- Exact classification from a visible description requires the
-- hidden property to be constant on every description fiber.
theorem classifier_fiber_necessity {H D : Type} (obs : H → D)
    (independent : H → Prop) (r : D → Prop)
    (hr : ∀ h, r (obs h) ↔ independent h)
    (x y : H) (he : obs x = obs y) :
    independent x ↔ independent y := by
  have hx := hr x
  rw [he] at hx
  exact hx.symm.trans (hr y)

theorem classifier_fiber_sufficiency {H D : Type} (obs : H → D)
    (independent : H → Prop)
    (hf : ∀ x y, obs x = obs y → (independent x ↔ independent y)) :
    ∃ r : D → Prop, ∀ h, r (obs h) ↔ independent h := by
  refine ⟨fun d => ∃ x, obs x = d ∧ independent x, ?_⟩
  intro h
  constructor
  · rintro ⟨x, hx, hi⟩
    exact (hf x h hx).mp hi
  · intro hi
    exact ⟨h, rfl, hi⟩

theorem classifier_fiber_exact {H D : Type} (obs : H → D)
    (independent : H → Prop) :
    (∃ r : D → Prop, ∀ h, r (obs h) ↔ independent h) ↔
      (∀ x y, obs x = obs y → (independent x ↔ independent y)) := by
  constructor
  · rintro ⟨r, hr⟩
    exact classifier_fiber_necessity obs independent r hr
  · exact classifier_fiber_sufficiency obs independent

theorem hidden_disagreement_blocks_classifier {H D : Type}
    (obs : H → D) (independent : H → Prop) (x y : H)
    (he : obs x = obs y) (hx : independent x) (hy : ¬ independent y) :
    ¬ ∃ r : D → Prop, ∀ h, r (obs h) ↔ independent h := by
  intro hr
  exact hy (((classifier_fiber_exact obs independent).mp hr x y he).mp hx)

-- No claim that real historical or doxastic independence actually has
-- such a pair; that is a substantive hypothesis about the description.

end OIT.UnfoundedSupport

#print axioms OIT.UnfoundedSupport.reach_inside
#print axioms OIT.UnfoundedSupport.reach_excludes_unfounded
#print axioms OIT.UnfoundedSupport.complement_unfounded
#print axioms OIT.UnfoundedSupport.no_unfounded_iff_reach
#print axioms OIT.UnfoundedSupport.every_unfounded_in_complement
#print axioms OIT.UnfoundedSupport.infinite_support
#print axioms OIT.UnfoundedSupport.infinite_no_self
#print axioms OIT.UnfoundedSupport.infinite_unfounded
#print axioms OIT.UnfoundedSupport.infinite_not_reached
#print axioms OIT.UnfoundedSupport.isolated_unfounded
#print axioms OIT.UnfoundedSupport.empty_family
#print axioms OIT.UnfoundedSupport.veto
#print axioms OIT.UnfoundedSupport.family_antitone
#print axioms OIT.UnfoundedSupport.family_symmetry
#print axioms OIT.UnfoundedSupport.asymmetric_family
#print axioms OIT.UnfoundedSupport.opposed_member_asymmetric
#print axioms OIT.UnfoundedSupport.opposed_family_rejects
#print axioms OIT.UnfoundedSupport.opposed_family_symmetric
#print axioms OIT.UnfoundedSupport.classifier_fiber_necessity
#print axioms OIT.UnfoundedSupport.classifier_fiber_sufficiency
#print axioms OIT.UnfoundedSupport.classifier_fiber_exact
#print axioms OIT.UnfoundedSupport.hidden_disagreement_blocks_classifier
#eval Lean.versionString


/-! Review revision I: guard unanimity against empty admitted families.
This is an aggregation guard, not a theory of epistemic warrant. -/
namespace OIT.UnfoundedSupport

def LiveUnanimous {K P T : Type} (a : K → Prop)
    (w : K → P → T → Prop) (p : P) (t : T) : Prop :=
  (∃ k, a k) ∧ Unanimous a w p t

theorem live_unanimous_empty_rejects {K P T : Type} (a : K → Prop)
    (w : K → P → T → Prop) (p : P) (t : T)
    (he : ¬ ∃ k, a k) : ¬ LiveUnanimous a w p t :=
  fun h => he h.1

theorem live_unanimous_exact_of_nonempty {K P T : Type} (a : K → Prop)
    (w : K → P → T → Prop) (p : P) (t : T)
    (he : ∃ k, a k) : LiveUnanimous a w p t ↔ Unanimous a w p t :=
  ⟨fun h => h.2, fun h => ⟨he, h⟩⟩

theorem live_unanimous_has_witness {K P T : Type} (a : K → Prop)
    (w : K → P → T → Prop) (p : P) (t : T)
    (h : LiveUnanimous a w p t) : ∃ k, a k ∧ w k p t := by
  obtain ⟨k, hk⟩ := h.1
  exact ⟨k, hk, h.2 k hk⟩

theorem live_unanimous_not_both {K P T : Type} (a : K → Prop)
    (w : K → P → T → Prop) (p : P) (t u : T)
    (hex : ∀ k, a k → w k p t → w k p u → False)
    (ht : LiveUnanimous a w p t) (hu : LiveUnanimous a w p u) : False := by
  obtain ⟨k, hk⟩ := ht.1
  exact hex k hk (ht.2 k hk) (hu.2 k hk)

theorem empty_unanimity_regression :
    Unanimous (fun _ : Unit => False) (fun _ _ _ : Unit => False) () () ∧
    ¬ LiveUnanimous (fun _ : Unit => False) (fun _ _ _ : Unit => False) () () := by
  exact ⟨fun _ h => False.elim h, fun h => by
    obtain ⟨_, hk⟩ := h.1
    exact hk⟩

end OIT.UnfoundedSupport

#print axioms OIT.UnfoundedSupport.live_unanimous_empty_rejects
#print axioms OIT.UnfoundedSupport.live_unanimous_exact_of_nonempty
#print axioms OIT.UnfoundedSupport.live_unanimous_has_witness
#print axioms OIT.UnfoundedSupport.live_unanimous_not_both
#print axioms OIT.UnfoundedSupport.empty_unanimity_regression
