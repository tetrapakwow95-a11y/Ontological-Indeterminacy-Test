import Lean

/-!
OIT: Rushby–Oppenheimer–Zalta audit, phase I (candidate, not compiled).
Sources:
* Oppenheimer & Zalta, On Anselm's Ontological Argument in Proslogion II
  (2022), section 3: https://peoppenheimer.org/papers/ontological-2020.pdf
* Rushby, A Mechanically Assisted Examination of Vacuity and Question
  Begging in Anselm's Ontological Argument, updated May 2022, sections 2, 7–8:
  https://www.csl.sri.com/~rushby/papers/ontargbegsvac22.pdf

Only strict begging is represented here. Both published biconditional
examples are reproduced. The dialogue policy below is OUR restricted
surrogate for entitlement, not a definition attributed to either author.
Object language: propositional fragment of FOL with identity (A,B,C,E
can be represented by four nullary predicates, or by existential unary
sentences over nonempty domains). Lean Prop is used in the metalanguage.
-/
namespace OIT.RushbyZaltaAudit

structure Val where
  a : Prop
  b : Prop
  c : Prop
  e : Prop

abbrev Formula := Val → Prop

def Entails (p q : Formula) : Prop := ∀ v, p v → q v

def Ind (p q : Formula) : Prop :=
  (∃ v, p v ∧ q v) ∧ (∃ v, p v ∧ ¬ q v)

def Strict (p q c : Formula) : Prop :=
  Entails p (fun v => q v ↔ c v)

def A : Formula := fun v => v.a
def C : Formula := fun v => v.c
def AB : Formula := fun v => v.a ↔ v.b
def BC : Formula := fun v => v.b ↔ v.c
def AC : Formula := fun v => v.a ↔ v.c
def Core : Formula := fun v => AB v ∧ BC v

def v000 : Val := ⟨False, False, False, False⟩
def v111 : Val := ⟨True, True, True, True⟩
def v100 : Val := ⟨True, False, False, False⟩
def v110 : Val := ⟨True, True, False, False⟩

-- Published first argument: AB, BC ⊨ AC (symmetry of ↔ gives CA).
theorem first_valid : Entails Core AC := by
  intro v h
  exact h.1.trans h.2

-- Rushby's reply: BOTH premises of the first argument are flagged.
theorem first_strict_ab : Strict BC AB AC := by
  intro v h
  change (v.b ↔ v.c) at h
  change (v.a ↔ v.b) ↔ (v.a ↔ v.c)
  exact ⟨fun hab => hab.trans h, fun hac => hac.trans h.symm⟩

theorem first_strict_bc : Strict AB BC AC := by
  intro v h
  change (v.a ↔ v.b) at h
  change (v.b ↔ v.c) ↔ (v.a ↔ v.c)
  exact ⟨fun hbc => h.trans hbc, fun hac => h.symm.trans hac⟩

theorem first_minimal : ¬ Entails BC AC ∧ ¬ Entails AB AC := by
  constructor
  · intro h
    have hv : BC v100 := by simp [BC, v100]
    have hc : ¬ AC v100 := by simp [AC, v100]
    exact hc (h v100 hv)
  · intro h
    have hv : AB v110 := by simp [AB, v110]
    have hc : ¬ AC v110 := by simp [AC, v110]
    exact hc (h v110 hv)

-- Published second argument: AB, BC, A ⊨ C.
theorem second_valid : Entails (fun v => Core v ∧ A v) C := by
  intro v h
  exact h.1.2.mp (h.1.1.mp h.2)

theorem second_strict_a : Strict Core A C := by
  intro v h
  exact h.1.trans h.2

-- Additional strict flags in the second argument.
theorem second_strict_ab : Strict (fun v => BC v ∧ A v) AB C := by
  intro v h
  exact ⟨fun hab => h.1.mp (hab.mp h.2),
    fun hc => ⟨fun _ => h.1.mpr hc, fun _ => h.2⟩⟩

theorem second_strict_bc : Strict (fun v => AB v ∧ A v) BC C := by
  intro v h
  exact ⟨fun hbc => hbc.mp (h.1.mp h.2),
    fun hc => ⟨fun _ => hc, fun _ => h.1.mp h.2⟩⟩

theorem second_minimal :
    ¬ Entails (fun v => BC v ∧ A v) C ∧
    ¬ Entails (fun v => AB v ∧ A v) C ∧
    ¬ Entails Core C := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hv : BC v100 ∧ A v100 := by simp [BC, A, v100]
    have hc : ¬ C v100 := by simp [C, v100]
    exact hc (h v100 hv)
  · intro h
    have hv : AB v110 ∧ A v110 := by simp [AB, A, v110]
    have hc : ¬ C v110 := by simp [C, v110]
    exact hc (h v110 hv)
  · intro h
    have hv : Core v000 := by simp [Core, AB, BC, v000]
    have hc : ¬ C v000 := by simp [C, v000]
    exact hc (h v000 hv)

theorem second_indeterminate : Ind Core C := by
  constructor
  · exact ⟨v111, by simp [Core, AB, BC, C, v111]⟩
  · exact ⟨v000, by simp [Core, AB, BC, C, v000]⟩

/- Our dialogue model:
AB and BC and the independent bridge E → A are licensed in both contexts.
s indicates whether external evidence E is licensed.
g indicates whether C is allowed as a supporting assumption.
Entitlement is modeled as entailment from the licensed evidence, with C
excluded as an assumption (g=false). This is an explicit policy, not a
claim that any actual Anselm premise is or is not licensed.
-/
def Evidence (s g : Bool) : Formula := fun v =>
  Core v ∧ (v.e → v.a) ∧ (s = true → v.e) ∧ (g = true → v.c)

def Entitled (s : Bool) (p : Formula) : Prop :=
  Entails (Evidence s false) p

-- No inconsistency artifact: all four evidence configurations are satisfiable.
theorem evidence_consistent (s g : Bool) : ∃ v, Evidence s g v := by
  exact ⟨v111, by simp [Evidence, Core, AB, BC, v111]⟩

-- Exact audit of two routes of support: external source vs goal assumption.
theorem support_exact (s g : Bool) :
    Entails (Evidence s g) A ↔ s = true ∨ g = true := by
  constructor
  · intro h
    by_cases hs : s = true
    · exact Or.inl hs
    · by_cases hg : g = true
      · exact Or.inr hg
      · have hv : Evidence s g v000 := by
          simp [Evidence, Core, AB, BC, v000, hs, hg]
        exact False.elim (h v000 hv)
  · intro h v hv
    rcases hv with ⟨hcore, hea, he, hc⟩
    rcases h with hs | hg
    · exact hea (he hs)
    · exact hcore.1.mpr (hcore.2.mpr (hc hg))

theorem entitlement_exact (s : Bool) : Entitled s A ↔ s = true := by
  simpa [Entitled] using support_exact s false

theorem entitled_ab (s : Bool) : Entitled s AB := by
  intro v h
  exact h.1.1

theorem entitled_bc (s : Bool) : Entitled s BC := by
  intro v h
  exact h.1.2

-- A restricted instantiation of O&Z's second approximation (validity +
-- at least one unlicensed premise), not their full dialogical theory.
def DialogueFlag (s : Bool) : Prop :=
  Entails (fun v => Core v ∧ A v) C ∧
  (¬ Entitled s AB ∨ ¬ Entitled s BC ∨ ¬ Entitled s A)

theorem dialogue_exact (s : Bool) : DialogueFlag s ↔ s = false := by
  constructor
  · intro h
    have hn : ¬ Entitled s A := by
      rcases h.2 with hab | hbc | ha
      · exact False.elim (hab (entitled_ab s))
      · exact False.elim (hbc (entitled_bc s))
      · exact ha
    cases s with
    | false => rfl
    | true => exact False.elim (hn ((entitlement_exact true).2 rfl))
  · intro h
    subst s
    refine ⟨second_valid, Or.inr (Or.inr ?_)⟩
    intro he
    have hf := (entitlement_exact false).1 he
    cases hf

-- Same strict flag, different dialogue verdicts under our explicit policy.
theorem strict_dialogue_split :
    Strict Core A C ∧ DialogueFlag false ∧ ¬ DialogueFlag true := by
  refine ⟨second_strict_a, (dialogue_exact false).2 rfl, ?_⟩
  intro h
  have hf := (dialogue_exact true).1 h
  cases hf

-- Goal citation can supply the missing premise, without licensing it under
-- the policy that prohibits assuming the conclusion as evidence.
theorem goal_citation_only :
    Entails (Evidence false true) A ∧ ¬ Entitled false A := by
  refine ⟨(support_exact false true).2 (Or.inr rfl), ?_⟩
  intro h
  have hf := (entitlement_exact false).1 h
  cases hf

-- No classifier of the fixed formal triple alone matches both contexts.
-- This also covers any features computed deterministically from that triple.
theorem no_formal_classifier :
    ¬ ∃ k : Formula → Formula → Formula → Prop,
      ∀ s : Bool, k Core A C ↔ DialogueFlag s := by
  rintro ⟨k, hk⟩
  have h0 := (hk false).2 ((dialogue_exact false).2 rfl)
  have h1 := (hk true).1 h0
  have hf := (dialogue_exact true).1 h1
  cases hf

-- General OIT observation-fiber criterion (a standard factorization fact).
-- Exact semantic classification is possible iff the target is constant on
-- observational fibers. This says nothing about effective computability.
theorem classifier_exact {X Y : Type} (obs : X → Y) (target : X → Prop) :
    (∃ k : Y → Prop, ∀ x, k (obs x) ↔ target x) ↔
    (∀ x y, obs x = obs y → (target x ↔ target y)) := by
  constructor
  · rintro ⟨k, hk⟩ x y h
    have hx := hk x
    have hy := hk y
    rw [h] at hx
    exact hx.symm.trans hy
  · intro h
    refine ⟨fun o => ∃ x, obs x = o ∧ target x, ?_⟩
    intro x
    constructor
    · rintro ⟨y, hy, ht⟩
      exact (h y x hy).mp ht
    · intro ht
      exact ⟨x, rfl, ht⟩

#print axioms first_valid
#print axioms first_strict_ab
#print axioms first_strict_bc
#print axioms first_minimal
#print axioms second_valid
#print axioms second_strict_a
#print axioms second_strict_ab
#print axioms second_strict_bc
#print axioms second_minimal
#print axioms second_indeterminate
#print axioms evidence_consistent
#print axioms support_exact
#print axioms entitlement_exact
#print axioms entitled_ab
#print axioms entitled_bc
#print axioms dialogue_exact
#print axioms strict_dialogue_split
#print axioms goal_citation_only
#print axioms no_formal_classifier
#print axioms classifier_exact

end OIT.RushbyZaltaAudit