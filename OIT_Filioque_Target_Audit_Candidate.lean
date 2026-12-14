import Mathlib

/-! VI-6D: Filioque target sensitivity in a single-sorted first-order
relational reconstruction with ordinary equality. A principle token
is represented as an object in the semantic signature. This is a
chosen reification, not a claim that Catholic theology posits a fourth
divine person or a separately existing substance. No modal logic,
no thesis about the historical truth of the doctrine, no assertion
that actual spiration is exhausted by the participation relation.
-/
namespace OIT.FilioqueTargetAudit

structure Signature (D : Type) where
  father : D
  son : D
  spirit : D
  principle : D → Prop
  participates : D → D → Prop
  produces : D → D → Prop

variable {D : Type}

def Active (m : Signature D) (p : D) : Prop :=
  m.principle p ∧ m.produces p m.spirit

def FatherPart (m : Signature D) (p : D) : Prop :=
  Active m p ∧ m.participates m.father p

def SonPart (m : Signature D) (p : D) : Prop :=
  Active m p ∧ m.participates m.son p

def Both (m : Signature D) : Prop :=
  (∃ p, FatherPart m p) ∧ (∃ p, SonPart m p)

def JointAt (m : Signature D) (p : D) : Prop :=
  Active m p ∧ m.participates m.father p ∧ m.participates m.son p

def Joint (m : Signature D) : Prop := ∃ p, JointAt m p

def AtMostOne (m : Signature D) : Prop :=
  ∀ p q, Active m p → Active m q → p = q

def SingleJoint (m : Signature D) : Prop :=
  ∃ p, JointAt m p ∧ ∀ q, Active m q → q = p

def AllJoint (m : Signature D) : Prop :=
  ∀ p, Active m p → JointAt m p

def Covered (m : Signature D) : Prop :=
  ∀ p, Active m p → m.participates m.father p ∨ m.participates m.son p

def FatherFunctional (m : Signature D) : Prop :=
  ∀ p q, FatherPart m p → FatherPart m q → p = q

def SonFunctional (m : Signature D) : Prop :=
  ∀ p q, SonPart m p → SonPart m q → p = q

def DistinctPersons (m : Signature D) : Prop :=
  m.father ≠ m.son ∧ m.father ≠ m.spirit ∧ m.son ≠ m.spirit

def RoleSeparated (m : Signature D) : Prop :=
  ∀ p, Active m p → p ≠ m.father ∧ p ≠ m.son ∧ p ≠ m.spirit

def Base (m : Signature D) : Prop := DistinctPersons m ∧ Both m

theorem joint_both (m : Signature D) : Joint m → Both m := by
  rintro ⟨p, hp, hf, hs⟩
  exact ⟨⟨p, hp, hf⟩, ⟨p, hp, hs⟩⟩

theorem single_joint (m : Signature D) : SingleJoint m → Joint m := by
  rintro ⟨p, hp, _⟩
  exact ⟨p, hp⟩

theorem single_at_most_one (m : Signature D) : SingleJoint m → AtMostOne m := by
  rintro ⟨p, _, hp⟩ x y hx hy
  exact (hp x hx).trans (hp y hy).symm

theorem both_unique_joint (m : Signature D) (hu : AtMostOne m) :
    Both m → Joint m := by
  rintro ⟨⟨p, hp, hf⟩, ⟨q, hq, hs⟩⟩
  have he := hu q p hq hp
  subst q
  exact ⟨p, hp, hf, hs⟩

theorem single_exact_joint (m : Signature D) :
    SingleJoint m ↔ Joint m ∧ AtMostOne m := by
  constructor
  · intro h
    exact ⟨single_joint m h, single_at_most_one m h⟩
  · rintro ⟨⟨p, hp⟩, hu⟩
    exact ⟨p, hp, fun q hq => hu q p hq hp.1⟩

theorem single_exact_both (m : Signature D) :
    SingleJoint m ↔ Both m ∧ AtMostOne m := by
  constructor
  · intro h
    exact ⟨joint_both m (single_joint m h), single_at_most_one m h⟩
  · rintro ⟨hb, hu⟩
    exact (single_exact_joint m).mpr ⟨both_unique_joint m hu hb, hu⟩

theorem single_on_base (m : Signature D) (hb : Base m) :
    SingleJoint m ↔ AtMostOne m :=
  ⟨single_at_most_one m, fun h => (single_exact_both m).mpr ⟨hb.2,h⟩⟩

theorem single_all_joint (m : Signature D) :
    SingleJoint m → AllJoint m := by
  rintro ⟨p, hp, hu⟩ q hq
  have he := hu q hq
  subst q
  exact hp

theorem all_joint_on_both (m : Signature D) (hb : Both m) :
    AllJoint m → Joint m := by
  intro h
  obtain ⟨p, hp, _⟩ := hb.1
  exact ⟨p, h p hp⟩

theorem uniqueness_local (m : Signature D) (h : AtMostOne m) :
    FatherFunctional m ∧ SonFunctional m :=
  ⟨fun p q hp hq => h p q hp.1 hq.1,
    fun p q hp hq => h p q hp.1 hq.1⟩

theorem joint_coverage_local_exact (m : Signature D) (hj : Joint m) :
    AtMostOne m ↔ Covered m ∧ FatherFunctional m ∧ SonFunctional m := by
  constructor
  · intro hu
    obtain ⟨p, hp, hf, hs⟩ := hj
    refine ⟨?_, (uniqueness_local m hu).1, (uniqueness_local m hu).2⟩
    intro q hq
    have he := hu q p hq hp
    subst q
    exact Or.inl hf
  · rintro ⟨hc, hf, hs⟩
    obtain ⟨p, hp, hpf, hps⟩ := hj
    have eq (q : D) (hq : Active m q) : q = p := by
      rcases hc q hq with hqf | hqs
      · exact hf q p ⟨hq,hqf⟩ ⟨hp,hpf⟩
      · exact hs q p ⟨hq,hqs⟩ ⟨hp,hps⟩
    intro x y hx hy
    exact (eq x hx).trans (eq y hy).symm

theorem single_exact_local (m : Signature D) :
    SingleJoint m ↔ Joint m ∧ Covered m ∧ FatherFunctional m ∧ SonFunctional m := by
  constructor
  · intro h
    have hj := single_joint m h
    exact ⟨hj, (joint_coverage_local_exact m hj).mp (single_at_most_one m h)⟩
  · rintro ⟨hj, hc, hf, hs⟩
    exact (single_exact_joint m).mpr
      ⟨hj, (joint_coverage_local_exact m hj).mpr ⟨hc,hf,hs⟩⟩

theorem all_joint_functional (m : Signature D) (h : AllJoint m) :
    AtMostOne m ↔ FatherFunctional m :=
  ⟨fun hu => (uniqueness_local m hu).1,
    fun hf p q hp hq => hf p q ⟨hp,(h p hp).2.1⟩ ⟨hq,(h q hq).2.1⟩⟩

-- Same five objects in every model; no identification of persons.
-- Principle candidates are 3 and 4; they are not divine persons.
-- Parameters control joint participation, second active token, and
-- the participants of the second token, respectively.
abbrev mk (join second extraF extraS : Bool) : Signature (Fin 5) where
  father := 0
  son := 1
  spirit := 2
  principle := fun p => p = 3 ∨ p = 4
  participates := fun x p =>
    (p = 3 ∧ (x = 0 ∨ (x = 1 ∧ join = true))) ∨
    (p = 4 ∧ ((x = 0 ∧ extraF = true) ∨ (x = 1 ∧ extraS = true)))
  produces := fun p x => x = 2 ∧ (p = 3 ∨ (p = 4 ∧ second = true))

abbrev split := mk false true false true
abbrev single := mk true false false false
abbrev orphan := mk true true false false
abbrev twiceJoint := mk true true true true
abbrev fatherExtra := mk true true true false

theorem mk_distinct (a b c d : Bool) : DistinctPersons (mk a b c d) := by
  exact ⟨(by decide : (0 : Fin 5) ≠ 1), (by decide : (0 : Fin 5) ≠ 2),
    (by decide : (1 : Fin 5) ≠ 2)⟩

theorem mk_role_separated (a b c d : Bool) : RoleSeparated (mk a b c d) := by
  intro p hp
  have hp' : p = 3 ∨ p = 4 := hp.1
  rcases hp' with h | h
  · subst p
    exact ⟨(by decide : (3 : Fin 5) ≠ 0), (by decide : (3 : Fin 5) ≠ 1),
      (by decide : (3 : Fin 5) ≠ 2)⟩
  · subst p
    exact ⟨(by decide : (4 : Fin 5) ≠ 0), (by decide : (4 : Fin 5) ≠ 1),
      (by decide : (4 : Fin 5) ≠ 2)⟩

theorem split_both : Both split := by
  unfold Both FatherPart SonPart Active
  decide

theorem split_not_joint : ¬ Joint split := by
  unfold Joint JointAt Active
  decide

theorem split_covered : Covered split := by
  unfold Covered Active
  decide

theorem split_local_functional : FatherFunctional split ∧ SonFunctional split := by
  constructor
  · unfold FatherFunctional FatherPart Active
    intro p q
    fin_cases p <;> fin_cases q <;> decide
  · unfold SonFunctional SonPart Active
    intro p q
    fin_cases p <;> fin_cases q <;> decide

theorem single_witness : SingleJoint single := by
  unfold SingleJoint JointAt Active
  decide

theorem orphan_joint : Joint orphan := by
  unfold Joint JointAt Active
  decide

theorem orphan_not_covered : ¬ Covered orphan := by
  unfold Covered Active
  decide

theorem orphan_local_functional : FatherFunctional orphan ∧ SonFunctional orphan := by
  constructor
  · unfold FatherFunctional FatherPart Active
    intro p q
    fin_cases p <;> fin_cases q <;> decide
  · unfold SonFunctional SonPart Active
    intro p q
    fin_cases p <;> fin_cases q <;> decide

theorem twice_joint : Joint twiceJoint := by
  unfold Joint JointAt Active
  decide

theorem twice_all_joint : AllJoint twiceJoint := by
  unfold AllJoint JointAt Active
  decide

theorem twice_not_unique : ¬ AtMostOne twiceJoint := by
  unfold AtMostOne Active
  decide

theorem father_extra_joint : Joint fatherExtra := by
  unfold Joint JointAt Active
  decide

theorem father_extra_covered : Covered fatherExtra := by
  unfold Covered Active
  decide

theorem father_extra_asym :
    ¬ FatherFunctional fatherExtra ∧ SonFunctional fatherExtra := by
  constructor
  · intro h
    have hp : FatherPart fatherExtra (3 : Fin 5) := by
      unfold FatherPart Active
      decide
    have hq : FatherPart fatherExtra (4 : Fin 5) := by
      unfold FatherPart Active
      decide
    exact (by decide : (3 : Fin 5) ≠ 4) (h 3 4 hp hq)
  · unfold SonFunctional SonPart Active
    intro p q
    fin_cases p <;> fin_cases q <;> decide

theorem strict_hierarchy :
    (∃ m : Signature (Fin 5), Base m ∧ ¬ Joint m) ∧
    (∃ m : Signature (Fin 5), Base m ∧ Joint m ∧ ¬ SingleJoint m) ∧
    (∃ m : Signature (Fin 5), Base m ∧ SingleJoint m) := by
  exact ⟨⟨split, ⟨mk_distinct _ _ _ _, split_both⟩, split_not_joint⟩,
    ⟨twiceJoint, ⟨mk_distinct _ _ _ _, joint_both _ twice_joint⟩,
      twice_joint, fun h => twice_not_unique (single_at_most_one _ h)⟩,
    ⟨single, ⟨mk_distinct _ _ _ _, joint_both _ (single_joint _ single_witness)⟩,
      single_witness⟩⟩

theorem local_not_enough :
    ∃ m : Signature (Fin 5), Base m ∧ Joint m ∧
      FatherFunctional m ∧ SonFunctional m ∧ ¬ SingleJoint m := by
  exact ⟨orphan, ⟨mk_distinct _ _ _ _, joint_both _ orphan_joint⟩,
    orphan_joint, orphan_local_functional.1, orphan_local_functional.2,
    fun h => orphan_not_covered ((single_exact_local _).mp h).2.1⟩

theorem all_joint_not_enough :
    ∃ m : Signature (Fin 5), Base m ∧ AllJoint m ∧ ¬ SingleJoint m :=
  ⟨twiceJoint, ⟨mk_distinct _ _ _ _, joint_both _ twice_joint⟩,
    twice_all_joint, fun h => twice_not_unique (single_at_most_one _ h)⟩

end OIT.FilioqueTargetAudit

#print axioms OIT.FilioqueTargetAudit.joint_both
#print axioms OIT.FilioqueTargetAudit.single_joint
#print axioms OIT.FilioqueTargetAudit.single_at_most_one
#print axioms OIT.FilioqueTargetAudit.both_unique_joint
#print axioms OIT.FilioqueTargetAudit.single_exact_joint
#print axioms OIT.FilioqueTargetAudit.single_exact_both
#print axioms OIT.FilioqueTargetAudit.single_on_base
#print axioms OIT.FilioqueTargetAudit.single_all_joint
#print axioms OIT.FilioqueTargetAudit.all_joint_on_both
#print axioms OIT.FilioqueTargetAudit.uniqueness_local
#print axioms OIT.FilioqueTargetAudit.joint_coverage_local_exact
#print axioms OIT.FilioqueTargetAudit.single_exact_local
#print axioms OIT.FilioqueTargetAudit.all_joint_functional
#print axioms OIT.FilioqueTargetAudit.mk_distinct
#print axioms OIT.FilioqueTargetAudit.mk_role_separated
#print axioms OIT.FilioqueTargetAudit.split_both
#print axioms OIT.FilioqueTargetAudit.split_not_joint
#print axioms OIT.FilioqueTargetAudit.split_covered
#print axioms OIT.FilioqueTargetAudit.split_local_functional
#print axioms OIT.FilioqueTargetAudit.single_witness
#print axioms OIT.FilioqueTargetAudit.orphan_joint
#print axioms OIT.FilioqueTargetAudit.orphan_not_covered
#print axioms OIT.FilioqueTargetAudit.orphan_local_functional
#print axioms OIT.FilioqueTargetAudit.twice_joint
#print axioms OIT.FilioqueTargetAudit.twice_all_joint
#print axioms OIT.FilioqueTargetAudit.twice_not_unique
#print axioms OIT.FilioqueTargetAudit.father_extra_joint
#print axioms OIT.FilioqueTargetAudit.father_extra_covered
#print axioms OIT.FilioqueTargetAudit.father_extra_asym
#print axioms OIT.FilioqueTargetAudit.strict_hierarchy
#print axioms OIT.FilioqueTargetAudit.local_not_enough
#print axioms OIT.FilioqueTargetAudit.all_joint_not_enough
