import Mathlib

/-!
OIT — MetaCriterion Audit (candidate).

A relation J y x represents y being designated as a justificatory
predecessor of criterion x. Demand marks criteria that require such
justification. ClosedDemand requires a predecessor which itself remains
within Demand. WellFounded is metatheoretic, not an object-language
first-order axiom. The graph alone does not certify the epistemic
adequacy of any justification.

The obstruction is conditional: nonempty closed demand is incompatible
with well-foundedness. It does not establish that every epistemology
must accept closed demand or well-foundedness. Cyclic and non-well-founded
witnesses establish structural satisfiability only.

A second part distinguishes uniqueness of a justified ranking from
uniqueness of its justificatory criterion.
-/
namespace OIT.MetaCriterionAudit

def ClosedDemand {A : Type} (J : A → A → Prop) (D : A → Prop) : Prop :=
  ∀ x, D x → ∃ y, D y ∧ J y x

def OpenDemand {A : Type} (J : A → A → Prop) (D : A → Prop) : Prop :=
  ∀ x, D x → ∃ y, J y x

def Terminal {A : Type} (J : A → A → Prop) (x : A) : Prop :=
  ¬ ∃ y, J y x

def IrreflexiveJ {A : Type} (J : A → A → Prop) : Prop :=
  ∀ x, ¬ J x x

def AsymmetricJ {A : Type} (J : A → A → Prop) : Prop :=
  ∀ x y, J x y → ¬ J y x

def TransitiveJ {A : Type} (J : A → A → Prop) : Prop :=
  ∀ x y z, J x y → J y z → J x z

theorem closed_implies_open {A : Type} (J : A → A → Prop) (D : A → Prop)
    (h : ClosedDemand J D) : OpenDemand J D := by
  intro x hx
  obtain ⟨y, _, hy⟩ := h x hx
  exact ⟨y, hy⟩

theorem closed_wf_empty {A : Type} (J : A → A → Prop) (D : A → Prop)
    (hw : WellFounded J) (hc : ClosedDemand J D) : ∀ x, ¬ D x := by
  intro x
  have step : ∀ z : A, (∀ y, J y z → ¬ D y) → ¬ D z := by
    intro z ih hz
    obtain ⟨y, hy, hj⟩ := hc z hz
    exact ih y hj hy
  exact hw.induction x step

theorem nonempty_closed_not_wf {A : Type} (J : A → A → Prop) (D : A → Prop)
    (hc : ClosedDemand J D) (he : ∃ x, D x) : ¬ WellFounded J := by
  intro hw
  obtain ⟨x, hx⟩ := he
  exact closed_wf_empty J D hw hc x hx

theorem empty_demand_closed {A : Type} (J : A → A → Prop) (D : A → Prop)
    (he : ∀ x, ¬ D x) : ClosedDemand J D :=
  fun x hx => (he x hx).elim

theorem exact_closed_boundary {A : Type} (J : A → A → Prop) (D : A → Prop)
    (hw : WellFounded J) :
    ClosedDemand J D ↔ ∀ x, ¬ D x :=
  ⟨closed_wf_empty J D hw, empty_demand_closed J D⟩

-- A nonempty open demand can terminate outside the demand class.
theorem open_wf_exit {A : Type} (J : A → A → Prop) (D : A → Prop)
    (hw : WellFounded J) (ho : OpenDemand J D) (he : ∃ x, D x) :
    ∃ x y, D x ∧ ¬ D y ∧ J y x := by
  classical
  by_contra hn
  have hc : ClosedDemand J D := by
    intro x hx
    obtain ⟨y, hy⟩ := ho x hx
    by_cases hd : D y
    · exact ⟨y, hd, hy⟩
    · exact (hn ⟨x, y, hx, hd, hy⟩).elim
  exact nonempty_closed_not_wf J D hc he hw

theorem terminal_not_demanded {A : Type} (J : A → A → Prop) (D : A → Prop)
    (ho : OpenDemand J D) (x : A) (ht : Terminal J x) : ¬ D x :=
  fun hx => ht (ho x hx)

-- Every nonempty demanded class with well-founded J contains an
-- element without a demanded predecessor, whether or not open demand holds.
theorem demanded_minimal {A : Type} (J : A → A → Prop) (D : A → Prop)
    (hw : WellFounded J) (he : ∃ x, D x) :
    ∃ x, D x ∧ ∀ y, J y x → ¬ D y := by
  classical
  by_contra hn
  have hc : ClosedDemand J D := by
    intro x hx
    by_contra hp
    have hm : ∀ y, J y x → ¬ D y := by
      intro y hj hy
      exact hp ⟨y, hy, hj⟩
    exact hn ⟨x, hx, hm⟩
  exact nonempty_closed_not_wf J D hc he hw

-- A serial demand yields an infinite descending sequence given an
-- explicitly selected predecessor function. This needs no assumption
-- that such a sequence is a satisfactory form of justification.
def Selector {A : Type} (J : A → A → Prop) (D : A → Prop)
    (f : A → A) : Prop :=
  ∀ x, D x → D (f x) ∧ J (f x) x

def Chain {A : Type} (J : A → A → Prop) (D : A → Prop)
    (a : Nat → A) : Prop :=
  (∀ n, D (a n)) ∧ ∀ n, J (a (n + 1)) (a n)

def iterateFrom {A : Type} (f : A → A) (x : A) : Nat → A
  | 0 => x
  | n + 1 => f (iterateFrom f x n)

theorem selector_chain {A : Type} (J : A → A → Prop) (D : A → Prop)
    (f : A → A) (hs : Selector J D f) (x : A) (hx : D x) :
    Chain J D (iterateFrom f x) := by
  have hd : ∀ n, D (iterateFrom f x n) := by
    intro n
    induction n with
    | zero => exact hx
    | succ n ih => exact (hs (iterateFrom f x n) ih).1
  exact ⟨hd, fun n => (hs (iterateFrom f x n) (hd n)).2⟩

theorem closed_has_selector {A : Type} (J : A → A → Prop) (D : A → Prop)
    (hc : ClosedDemand J D) : ∃ f : A → A, Selector J D f := by
  classical
  have h : ∀ x : A, ∃ y : A, D x → D y ∧ J y x := by
    intro x
    by_cases hx : D x
    · obtain ⟨y, hy, hj⟩ := hc x hx
      exact ⟨y, fun _ => ⟨hy, hj⟩⟩
    · exact ⟨x, fun h => (hx h).elim⟩
  exact ⟨fun x => Classical.choose (h x), fun x hx => Classical.choose_spec (h x) hx⟩

theorem closed_nonempty_has_chain {A : Type} (J : A → A → Prop)
    (D : A → Prop) (hc : ClosedDemand J D) (he : ∃ x, D x) :
    ∃ a : Nat → A, Chain J D a := by
  obtain ⟨f, hf⟩ := closed_has_selector J D hc
  obtain ⟨x, hx⟩ := he
  exact ⟨iterateFrom f x, selector_chain J D f hf x hx⟩

-- Primitive endpoint: criterion true is justified by false.
def FiniteJ (y x : Bool) : Prop := y = false ∧ x = true
def FiniteD (x : Bool) : Prop := x = true

theorem finite_wf : WellFounded FiniteJ := by
  constructor
  intro x
  apply Acc.intro
  intro y hy
  apply Acc.intro
  intro z hz
  exact ((by decide : (false : Bool) ≠ true) (hy.1.symm.trans hz.2)).elim

theorem finite_open : OpenDemand FiniteJ FiniteD :=
  fun x hx => ⟨false, rfl, hx⟩

theorem finite_terminal : Terminal FiniteJ false := by
  rintro ⟨y, hy⟩
  exact (by decide : (false : Bool) ≠ true) hy.2

theorem finite_nonempty : ∃ x, FiniteD x := ⟨true, rfl⟩

theorem finite_not_closed : ¬ ClosedDemand FiniteJ FiniteD :=
  fun h => nonempty_closed_not_wf FiniteJ FiniteD h finite_nonempty finite_wf

theorem primitive_endpoint_model :
    WellFounded FiniteJ ∧ OpenDemand FiniteJ FiniteD ∧
    (∃ x, FiniteD x) ∧ Terminal FiniteJ false ∧
    ¬ FiniteD false ∧ ¬ ClosedDemand FiniteJ FiniteD :=
  ⟨finite_wf, finite_open, finite_nonempty, finite_terminal,
    (by change (false : Bool) ≠ true; decide), finite_not_closed⟩

-- Mutual justification: irreflexivity alone does not exclude cycles.
def CycleJ (y x : Bool) : Prop := y ≠ x
def AllD {A : Type} (_ : A) : Prop := True

theorem cycle_closed : ClosedDemand CycleJ AllD := by
  intro x _
  cases x
  · exact ⟨true, True.intro, (by change (true : Bool) ≠ false; decide)⟩
  · exact ⟨false, True.intro, (by change (false : Bool) ≠ true; decide)⟩

theorem cycle_irreflexive : IrreflexiveJ CycleJ := fun _ h => h rfl

theorem cycle_not_asymmetric : ¬ AsymmetricJ CycleJ := by
  intro h
  exact h false true (by change (false : Bool) ≠ true; decide)
    (by change (true : Bool) ≠ false; decide)

theorem cyclic_model :
    ClosedDemand CycleJ AllD ∧ IrreflexiveJ CycleJ ∧
    ¬ AsymmetricJ CycleJ ∧ ¬ WellFounded CycleJ :=
  ⟨cycle_closed, cycle_irreflexive, cycle_not_asymmetric,
    nonempty_closed_not_wf CycleJ AllD cycle_closed ⟨true, True.intro⟩⟩

-- Strict infinite regress: transitive, asymmetric, irreflexive,
-- and closed demand. J y x means x < y.
def RegressJ (y x : Nat) : Prop := x < y

theorem regress_closed : ClosedDemand RegressJ AllD :=
  fun x _ => ⟨x + 1, True.intro, Nat.lt_succ_self x⟩

theorem regress_irreflexive : IrreflexiveJ RegressJ :=
  fun x => Nat.lt_irrefl x

theorem regress_asymmetric : AsymmetricJ RegressJ := by
  intro x y h k
  exact (Nat.lt_irrefl x) (Nat.lt_trans k h)

theorem regress_transitive : TransitiveJ RegressJ :=
  fun _ _ _ h k => Nat.lt_trans k h

theorem regress_explicit_chain : Chain RegressJ AllD (fun n => n) :=
  ⟨fun _ => True.intro, fun n => Nat.lt_succ_self n⟩

theorem strict_regress_model :
    ClosedDemand RegressJ AllD ∧ IrreflexiveJ RegressJ ∧
    AsymmetricJ RegressJ ∧ TransitiveJ RegressJ ∧
    ¬ WellFounded RegressJ :=
  ⟨regress_closed, regress_irreflexive, regress_asymmetric, regress_transitive,
    nonempty_closed_not_wf RegressJ AllD regress_closed ⟨0, True.intro⟩⟩

-- Meta-level selection. Justified is a designated class of criteria;
-- Verdict maps a criterion to a ranking outcome. Distinct criteria
-- need not give distinct outcomes.
def JustifiedUnique {C : Type} (J : C → Prop) : Prop :=
  ∀ c d, J c → J d → c = d

def OutcomeUnique {C V : Type} (J : C → Prop) (v : C → V) : Prop :=
  ∀ c d, J c → J d → v c = v d

def OutcomeSupported {C V : Type} (J : C → Prop) (v : C → V) (o : V) : Prop :=
  ∀ c, J c → v c = o

theorem criterion_unique_implies_outcome_unique {C V : Type}
    (J : C → Prop) (v : C → V) (h : JustifiedUnique J) :
    OutcomeUnique J v :=
  fun c d hc hd => congrArg v (h c d hc hd)

theorem outcome_unique_with_injective {C V : Type}
    (J : C → Prop) (v : C → V) (hi : Function.Injective v)
    (h : OutcomeUnique J v) : JustifiedUnique J :=
  fun c d hc hd => hi (h c d hc hd)

theorem exact_common_outcome {C V : Type}
    (J : C → Prop) (v : C → V) (he : ∃ c, J c) :
    OutcomeUnique J v ↔ ∃ o, OutcomeSupported J v o := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := he
    exact ⟨v c, fun d hd => h d c hd hc⟩
  · rintro ⟨o, ho⟩ c d hc hd
    exact (ho c hc).trans (ho d hd).symm

theorem common_outcome_unique {C V : Type}
    (J : C → Prop) (v : C → V) (he : ∃ c, J c)
    (a b : V) (ha : OutcomeSupported J v a) (hb : OutcomeSupported J v b) :
    a = b := by
  obtain ⟨c, hc⟩ := he
  exact (ha c hc).symm.trans (hb c hc)

theorem no_unique_criterion : ¬ JustifiedUnique (AllD : Bool → Prop) := by
  intro h
  exact (by decide : (false : Bool) ≠ true) (h false true True.intro True.intro)

theorem multiple_criteria_same_outcome :
    ¬ JustifiedUnique (AllD : Bool → Prop) ∧
    OutcomeUnique AllD (fun _ : Bool => true) :=
  ⟨no_unique_criterion, fun _ _ _ _ => rfl⟩

theorem multiple_criteria_different_outcomes :
    ¬ OutcomeUnique (AllD : Bool → Prop) (id : Bool → Bool) := by
  intro h
  exact (by decide : (false : Bool) ≠ true) (h false true True.intro True.intro)

theorem divergent_outcomes_no_common {C V : Type}
    (J : C → Prop) (v : C → V)
    (c d : C) (hc : J c) (hd : J d) (hne : v c ≠ v d) :
    ¬ ∃ o, OutcomeSupported J v o := by
  rintro ⟨o, ho⟩
  exact hne ((ho c hc).trans (ho d hd).symm)

end OIT.MetaCriterionAudit

#print axioms OIT.MetaCriterionAudit.closed_implies_open
#print axioms OIT.MetaCriterionAudit.closed_wf_empty
#print axioms OIT.MetaCriterionAudit.nonempty_closed_not_wf
#print axioms OIT.MetaCriterionAudit.empty_demand_closed
#print axioms OIT.MetaCriterionAudit.exact_closed_boundary
#print axioms OIT.MetaCriterionAudit.open_wf_exit
#print axioms OIT.MetaCriterionAudit.terminal_not_demanded
#print axioms OIT.MetaCriterionAudit.demanded_minimal
#print axioms OIT.MetaCriterionAudit.selector_chain
#print axioms OIT.MetaCriterionAudit.closed_has_selector
#print axioms OIT.MetaCriterionAudit.closed_nonempty_has_chain
#print axioms OIT.MetaCriterionAudit.finite_wf
#print axioms OIT.MetaCriterionAudit.finite_open
#print axioms OIT.MetaCriterionAudit.finite_terminal
#print axioms OIT.MetaCriterionAudit.finite_nonempty
#print axioms OIT.MetaCriterionAudit.finite_not_closed
#print axioms OIT.MetaCriterionAudit.primitive_endpoint_model
#print axioms OIT.MetaCriterionAudit.cycle_closed
#print axioms OIT.MetaCriterionAudit.cycle_irreflexive
#print axioms OIT.MetaCriterionAudit.cycle_not_asymmetric
#print axioms OIT.MetaCriterionAudit.cyclic_model
#print axioms OIT.MetaCriterionAudit.regress_closed
#print axioms OIT.MetaCriterionAudit.regress_irreflexive
#print axioms OIT.MetaCriterionAudit.regress_asymmetric
#print axioms OIT.MetaCriterionAudit.regress_transitive
#print axioms OIT.MetaCriterionAudit.regress_explicit_chain
#print axioms OIT.MetaCriterionAudit.strict_regress_model
#print axioms OIT.MetaCriterionAudit.criterion_unique_implies_outcome_unique
#print axioms OIT.MetaCriterionAudit.outcome_unique_with_injective
#print axioms OIT.MetaCriterionAudit.exact_common_outcome
#print axioms OIT.MetaCriterionAudit.common_outcome_unique
#print axioms OIT.MetaCriterionAudit.no_unique_criterion
#print axioms OIT.MetaCriterionAudit.multiple_criteria_same_outcome
#print axioms OIT.MetaCriterionAudit.multiple_criteria_different_outcomes
#print axioms OIT.MetaCriterionAudit.divergent_outcomes_no_common
#eval Lean.versionString
