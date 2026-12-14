namespace DeEnteAudit01

structure Base
    {α ρ : Type}
    (g : α) (e : ρ)
    (I : α → Prop)
    (C : α → α → Prop)
    (P D : α → ρ → Prop) : Prop where
  uniqueEsse : ∀ x, I x ↔ x = g
  firstCause : ∀ x, x ≠ g → C g x
  uncaused : ∀ y, ¬ C y g
  receivedPotency : ∀ x y, C y x → P x e
  noEssePotency : ¬ P g e
  noAddition : ∀ r, ¬ D g r

def sameEsse (x : Bool) : Prop :=
  x = false

def causes (y x : Bool) : Prop :=
  y = false ∧ x = true

def pot (b x r : Bool) : Prop :=
  (x = true ∧ r = false) ∨
  (b = true ∧ x = false ∧ r = true)

def addable (x r : Bool) : Prop :=
  x = true ∧ r = false

theorem base_model (b : Bool) :
    Base false false sameEsse causes
      (pot b) addable := by
  constructor
  · intro x
    exact Iff.rfl
  · intro x hx
    cases x with
    | false => exact False.elim (hx rfl)
    | true => simp [causes]
  · intro y
    simp [causes]
  · intro x y h
    exact Or.inl ⟨h.2, rfl⟩
  · simp [pot]
  · intro r
    simp [addable]

theorem pure_model :
    ∀ r, ¬ pot false false r := by
  intro r
  cases r <;> simp [pot]

theorem mixed_model :
    ¬ (∀ r, ¬ pot true false r) := by
  intro h
  exact h true (by simp [pot])

theorem positive_certificate :
    Base false false sameEsse causes
      (pot false) addable ∧
    (∀ r, ¬ pot false false r) :=
  ⟨base_model false, pure_model⟩

theorem negative_certificate :
    Base false false sameEsse causes
      (pot true) addable ∧
    ¬ (∀ r, ¬ pot true false r) :=
  ⟨base_model true, mixed_model⟩

theorem bridge_suffices
    {α ρ : Type}
    {g : α} {e : ρ}
    {I : α → Prop}
    {C : α → α → Prop}
    {P D : α → ρ → Prop}
    (h : Base g e I C P D)
    (bridge : ∀ x r, P x r → D x r) :
    ∀ r, ¬ P g r := by
  intro r hp
  exact h.noAddition r (bridge g r hp)

#print axioms base_model
#print axioms pure_model
#print axioms mixed_model
#print axioms positive_certificate
#print axioms negative_certificate
#print axioms bridge_suffices

end DeEnteAudit01
