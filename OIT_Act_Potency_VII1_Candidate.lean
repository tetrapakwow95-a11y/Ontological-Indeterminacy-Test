import Mathlib

/-! OIT Cycle VII-1: local act/passive-potency and actualization audit.
Sources: ST I q.2 a.3; SCG I c.13 and c.16 (especially paragraphs 3, 7).
https://www.newadvent.org/summa/1002.htm
https://isidore.co/aquinas/english/ContraGentiles1.htm

Two sorts (entities and respects), at a fixed stage. P is passive potency
for the same respect in which A denotes actuality, not active power.
R is actual exercise of actualization, NOT the entire ontological
priority relation or a transitive essentially ordered dependence relation.
No modal quantifiers, no temporal semantics, no claim of historical
completeness. Pure denotes absence of passive potency; PureMover adds
actual exercise of agency. Unmoved means no current incoming R.
The bridge in SCG I.16.3 is separately tested below with a priority
relation D; its identification with actualization is not assumed.
-/
namespace OIT.ActPotencyVII1

structure Model where
  X : Type
  S : Type
  A : X → S → Prop
  P : X → S → Prop
  M : X → S → Prop
  R : X → X → S → Prop

structure Base (m : Model) : Prop where
  motionExists : ∃ x r, m.M x r
  exclusion : ∀ x r, ¬ (m.A x r ∧ m.P x r)
  motionPotency : ∀ x r, m.M x r → m.P x r
  actualizer : ∀ y x r, m.R y x r → m.A y r ∧ m.P x r
  motionCause : ∀ x r, m.M x r → ∃ y, m.R y x r
  actualMotion : ∀ y x r, m.R y x r → m.M x r

def Mover (m : Model) (x : m.X) : Prop := ∃ y r, m.R x y r
def Unmoved (m : Model) (x : m.X) : Prop := ∀ y r, ¬ m.R y x r
def First (m : Model) (x : m.X) : Prop := Mover m x ∧ Unmoved m x
def Pure (m : Model) (x : m.X) : Prop := ∀ r, ¬ m.P x r
def PureMover (m : Model) (x : m.X) : Prop := Mover m x ∧ Pure m x

theorem no_self (m : Model) (h : Base m) (x : m.X) (r : m.S) :
    ¬ m.R x x r := by
  intro hr
  exact h.exclusion x r (h.actualizer x x r hr)

theorem same_respect_no_chain (m : Model) (h : Base m)
    (a b c : m.X) (r : m.S) :
    m.R a b r → ¬ m.R b c r := by
  intro hab hbc
  exact h.exclusion b r ⟨(h.actualizer b c r hbc).1,
    (h.actualizer a b r hab).2⟩

theorem motion_iff_incoming (m : Model) (h : Base m) (x : m.X) (r : m.S) :
    m.M x r ↔ ∃ y, m.R y x r := by
  constructor
  · exact h.motionCause x r
  · rintro ⟨y, hy⟩
    exact h.actualMotion y x r hy

theorem unmoved_iff_no_motion (m : Model) (h : Base m) (x : m.X) :
    Unmoved m x ↔ ∀ r, ¬ m.M x r := by
  constructor
  · intro hu r hm
    obtain ⟨y, hy⟩ := h.motionCause x r hm
    exact hu y r hy
  · intro hn y r hr
    exact hn r (h.actualMotion y x r hr)

theorem pure_unmoved (m : Model) (h : Base m) (x : m.X) :
    Pure m x → Unmoved m x := by
  intro hp y r hr
  exact hp r (h.actualizer y x r hr).2

theorem pure_mover_first (m : Model) (h : Base m) (x : m.X) :
    PureMover m x → First m x := by
  intro hp
  exact ⟨hp.1, pure_unmoved m h x hp.2⟩

-- One actualization edge. Extra passive potency in another respect is
-- neither currently exercised nor ruled out by the local premises.
abbrev single (extra : Bool) : Model where
  X := Bool
  S := Bool
  A := fun x r => x = false ∧ r = false
  P := fun x r => (x = true ∧ r = false) ∨
    (extra = true ∧ x = false ∧ r = true)
  M := fun x r => x = true ∧ r = false
  R := fun y x r => y = false ∧ x = true ∧ r = false

theorem single_base (extra : Bool) : Base (single extra) := by
  refine ⟨⟨true, false, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x r
    cases x <;> cases r <;> simp [single]
  · intro x r hm
    exact Or.inl hm
  · intro y x r hr
    exact ⟨⟨hr.1, hr.2.2⟩, Or.inl hr.2⟩
  · intro x r hm
    exact ⟨false, rfl, hm⟩
  · intro y x r hr
    exact hr.2

theorem single_first (extra : Bool) : First (single extra) false := by
  refine ⟨⟨true, false, rfl, rfl, rfl⟩, ?_⟩
  intro y r hr
  exact Bool.noConfusion hr.2.1

theorem single_no_pure : ¬ ∃ x, Pure (single true) x := by
  rintro ⟨x, hx⟩
  cases x
  · exact hx true (Or.inr ⟨rfl, rfl, rfl⟩)
  · exact hx false (Or.inl ⟨rfl, rfl⟩)

theorem single_pure_mover : PureMover (single false) false := by
  refine ⟨(single_first false).1, ?_⟩
  intro r
  simp [single]

theorem single_relation_exact (extra : Bool) (y x : Bool) :
    (∃ r, (single extra).R y x r) ↔ y = false ∧ x = true := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨hr.1, hr.2.1⟩
  · rintro ⟨hy, hx⟩
    exact ⟨false, hy, hx, rfl⟩

-- The entity-level R graph has just one edge, so no two-step path.
theorem single_no_two_steps (extra : Bool) (a b c : Bool) :
    (∃ r, (single extra).R a b r) →
    ¬ (∃ s, (single extra).R b c s) := by
  rintro ⟨r, hr⟩ ⟨s, hs⟩
  exact Bool.noConfusion (hr.2.1.symm.trans hs.1)

-- Cross-respect reciprocal actualization is not excluded by local rules.
abbrev cross : Model where
  X := Bool
  S := Bool
  A := fun x r => x = r
  P := fun x r => x ≠ r
  M := fun x r => x ≠ r
  R := fun y x r => y = r ∧ x ≠ r

theorem cross_base : Base cross := by
  refine ⟨⟨true, false, by decide⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x r h
    exact h.2 h.1
  · intro x r h
    exact h
  · intro y x r h
    exact h
  · intro x r h
    exact ⟨r, rfl, h⟩
  · intro y x r h
    exact h.2

theorem cross_reciprocal :
    cross.R false true false ∧ cross.R true false true := by
  exact ⟨⟨rfl, by decide⟩, ⟨rfl, by decide⟩⟩

theorem cross_no_unmoved : ¬ ∃ x, Unmoved cross x := by
  rintro ⟨x, hx⟩
  cases x
  · exact hx true true ⟨rfl, by decide⟩
  · exact hx false false ⟨rfl, by decide⟩

theorem cross_no_first : ¬ ∃ x, First cross x := by
  rintro ⟨x, hx⟩
  exact cross_no_unmoved ⟨x, hx.2⟩

-- SCG I.16.3: potency implies something ontologically prior.
-- D and R are kept separate, to avoid assuming an equivocation.
def PriorRoot (m : Model) (D : m.X → m.X → Prop) (x : m.X) : Prop :=
  ∀ y, ¬ D y x

def PotencyPrior (m : Model) (D : m.X → m.X → Prop) : Prop :=
  ∀ x r, m.P x r → ∃ y, D y x

theorem priority_root_pure (m : Model) (D : m.X → m.X → Prop)
    (hp : PotencyPrior m D) (x : m.X) (hx : PriorRoot m D x) :
    Pure m x := by
  intro r hr
  obtain ⟨y, hy⟩ := hp x r hr
  exact hx y hy

def Incoming (m : Model) (y x : m.X) : Prop := ∃ r, m.R y x r

theorem first_pure_with_priority_bridge (m : Model) (D : m.X → m.X → Prop)
    (hp : PotencyPrior m D)
    (hb : ∀ y x, D y x → ∃ r, m.R y x r)
    (x : m.X) (hx : First m x) : PureMover m x := by
  refine ⟨hx.1, priority_root_pure m D hp x ?_⟩
  intro y hy
  obtain ⟨r, hr⟩ := hb y x hy
  exact hx.2 y r hr

theorem first_not_pure_countermodel :
    Base (single true) ∧ (∃ x, First (single true) x) ∧
      ¬ (∃ x, Pure (single true) x) :=
  ⟨single_base true, ⟨false, single_first true⟩, single_no_pure⟩

theorem first_and_pure_positive :
    Base (single false) ∧ ∃ x, First (single false) x ∧
      PureMover (single false) x :=
  ⟨single_base false, ⟨false, single_first false, single_pure_mover⟩⟩

end OIT.ActPotencyVII1

#print axioms OIT.ActPotencyVII1.no_self
#print axioms OIT.ActPotencyVII1.same_respect_no_chain
#print axioms OIT.ActPotencyVII1.motion_iff_incoming
#print axioms OIT.ActPotencyVII1.unmoved_iff_no_motion
#print axioms OIT.ActPotencyVII1.pure_unmoved
#print axioms OIT.ActPotencyVII1.pure_mover_first
#print axioms OIT.ActPotencyVII1.single_base
#print axioms OIT.ActPotencyVII1.single_first
#print axioms OIT.ActPotencyVII1.single_no_pure
#print axioms OIT.ActPotencyVII1.single_pure_mover
#print axioms OIT.ActPotencyVII1.single_relation_exact
#print axioms OIT.ActPotencyVII1.single_no_two_steps
#print axioms OIT.ActPotencyVII1.cross_base
#print axioms OIT.ActPotencyVII1.cross_reciprocal
#print axioms OIT.ActPotencyVII1.cross_no_unmoved
#print axioms OIT.ActPotencyVII1.cross_no_first
#print axioms OIT.ActPotencyVII1.priority_root_pure
#print axioms OIT.ActPotencyVII1.first_pure_with_priority_bridge
#print axioms OIT.ActPotencyVII1.first_not_pure_countermodel
#print axioms OIT.ActPotencyVII1.first_and_pure_positive
