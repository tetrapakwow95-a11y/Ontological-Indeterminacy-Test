/-!
De ente et essentia II: reception, passive potency, and addability.
Source: https://sourcebooks.fordham.edu/basis/aquinas-esse.asp
Chapter IV: actual reception implies potency in the relevant respect.
Chapter V: divine esse excludes additions.
This is a local reconstruction, not a complete account of Thomistic metaphysics.
R = actual reception from another (existentially abstracted).
P = passive potency; K = capacity for reception; D = possible addition.
K and D are primitive predicates in a nonmodal, two-sorted language.
The two bridge clauses below are tested, not attributed verbatim to Aquinas.
-/
namespace DeEnteAudit02

structure Base {X S : Type} (g : X)
    (R P K D : X → S → Prop) : Prop where
  receiptPotency : ∀ x r, R x r → P x r
  receiptCapacity : ∀ x r, R x r → K x r
  receiptAddition : ∀ x r, R x r → D x r
  noReceipt : ∀ r, ¬ R g r
  noAddition : ∀ r, ¬ D g r

def rec (x r : Bool) : Prop := x = true ∧ r = false

def variant (b x r : Bool) : Prop :=
  rec x r ∨ (b = true ∧ x = false ∧ r = true)

theorem base_model (b c : Bool) :
    Base false rec (variant b) (variant c) rec := by
  constructor
  · intro x r h
    exact Or.inl h
  · intro x r h
    exact Or.inl h
  · intro x r h
    exact h
  · intro r
    simp [rec]
  · intro r
    simp [rec]

theorem pure_positive : ∀ r, ¬ variant false false r := by
  intro r
  simp [variant, rec]

theorem mixed_negative : ¬ (∀ r, ¬ variant true false r) := by
  intro h
  exact h true (by simp [variant])

theorem bridge_chain {X S : Type} {g : X}
    {R P K D : X → S → Prop} (h : Base g R P K D)
    (pk : ∀ x r, P x r → K x r)
    (kd : ∀ x r, K x r → D x r) :
    ∀ r, ¬ P g r := by
  intro r hp
  exact h.noAddition r (kd g r (pk g r hp))

-- The potency-to-capacity clause alone does not suffice.
theorem capacity_only_countermodel :
    Base false rec (variant true) (variant true) rec ∧
    (∀ x r, variant true x r → variant true x r) ∧
    ¬ (∀ r, ¬ variant true false r) := by
  exact ⟨base_model true true, fun _ _ h => h, mixed_negative⟩

-- The capacity-to-addition clause alone does not suffice.
theorem addition_only_countermodel :
    Base false rec (variant true) (variant false) rec ∧
    (∀ x r, variant false x r → rec x r) ∧
    ¬ (∀ r, ¬ variant true false r) := by
  refine ⟨base_model true false, ?_, mixed_negative⟩
  intro x r h
  rcases h with h | h
  · exact h
  · exact Bool.noConfusion h.1

theorem both_bridges_consistent :
    Base false rec (variant false) (variant false) rec ∧
    (∀ x r, variant false x r → variant false x r) ∧
    (∀ x r, variant false x r → rec x r) ∧
    (∀ r, ¬ variant false false r) := by
  refine ⟨base_model false false, (fun _ _ h => h), ?_, pure_positive⟩
  intro x r h
  rcases h with h | h
  · exact h
  · exact Bool.noConfusion h.1

end DeEnteAudit02

#print axioms DeEnteAudit02.base_model
#print axioms DeEnteAudit02.pure_positive
#print axioms DeEnteAudit02.mixed_negative
#print axioms DeEnteAudit02.bridge_chain
#print axioms DeEnteAudit02.capacity_only_countermodel
#print axioms DeEnteAudit02.addition_only_countermodel
#print axioms DeEnteAudit02.both_bridges_consistent
