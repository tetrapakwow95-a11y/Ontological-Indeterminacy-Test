import Lean

/-!
Phase IV: provenance and dependency audit.
Rules are AND-hyperedges (all premises required); alternatives are OR.
A proof is a finite derivation from explicitly designated trusted sources.
A dependency graph is only a projection of the rules, not an epistemic
oracle. Goal avoidance is a conservative, syntactic provenance policy;
the external validity of seeds and rules is not asserted.
This is an OIT extension, not an attribution to the historical authors.
-/
namespace OIT.RushbyZaltaPhaseIV

universe u
abbrev Seeds (V : Type u) := V → Prop
abbrev Rules (V : Type u) := List V → V → Prop

inductive Proof {V : Type u} (s : Seeds V) (r : Rules V) : V → Prop where
  | seed {p : V} : s p → Proof s r p
  | fire {ps : List V} {q : V} :
      r ps q → (∀ p, p ∈ ps → Proof s r p) → Proof s r q

def Closed {V : Type u} (s : Seeds V) (r : Rules V) (k : V → Prop) : Prop :=
  (∀ p, s p → k p) ∧
  (∀ ps q, r ps q → (∀ p, p ∈ ps → k p) → k q)

theorem proof_closed {V : Type u} {s : Seeds V} {r : Rules V}
    {k : V → Prop} (hc : Closed s r k) {q : V} (h : Proof s r q) : k q := by
  induction h with
  | seed hs => exact hc.1 _ hs
  | fire hr hp ih => exact hc.2 _ _ hr ih

theorem proof_is_closed {V : Type u} (s : Seeds V) (r : Rules V) :
    Closed s r (Proof s r) :=
  ⟨fun _ h => Proof.seed h, fun _ _ hr hp => Proof.fire hr hp⟩

-- Least closed set, not the greatest/self-supporting fixed point.
theorem least_closed_exact {V : Type u} (s : Seeds V) (r : Rules V) (q : V) :
    Proof s r q ↔ ∀ k : V → Prop, Closed s r k → k q := by
  constructor
  · intro hp k hk
    exact proof_closed hk hp
  · intro h
    exact h (Proof s r) (proof_is_closed s r)

theorem nonproof_cut_exact {V : Type u} (s : Seeds V) (r : Rules V) (q : V) :
    ¬ Proof s r q ↔ ∃ k : V → Prop, Closed s r k ∧ ¬ k q := by
  constructor
  · intro hn
    exact ⟨Proof s r, proof_is_closed s r, hn⟩
  · rintro ⟨k, hk, hn⟩ hp
    exact hn (proof_closed hk hp)

theorem proof_monotone {V : Type u} {s t : Seeds V} {r w : Rules V}
    (hs : ∀ p, s p → t p) (hr : ∀ ps q, r ps q → w ps q)
    {q : V} (h : Proof s r q) : Proof t w q := by
  apply proof_closed (s := s) (r := r) (k := Proof t w) ?_ h
  exact ⟨fun p hp => Proof.seed (hs p hp),
    fun ps q hRule hPrem => Proof.fire (hr ps q hRule) hPrem⟩

def Edge {V : Type u} (r : Rules V) (p q : V) : Prop :=
  ∃ ps, r ps q ∧ p ∈ ps

inductive Reach {V : Type u} (r : Rules V) : V → V → Prop where
  | edge {p q : V} : Edge r p q → Reach r p q
  | join {p q z : V} : Reach r p q → Reach r q z → Reach r p z

def Cycle {V : Type u} (r : Rules V) (q : V) : Prop := Reach r q q

theorem mutual_cycle {V : Type u} {r : Rules V} {p q : V}
    (hp : Reach r p q) (hq : Reach r q p) : Cycle r p :=
  Reach.join hp hq

-- A graph cycle does not create a proof in the absence of seeds or
-- zero-premise rules.
theorem no_sources_no_proof {V : Type u} (s : Seeds V) (r : Rules V)
    (hs : ∀ p, ¬ s p)
    (hr : ∀ ps q, r ps q → ∃ p, p ∈ ps) (q : V) :
    ¬ Proof s r q := by
  intro h
  have hc : Closed s r (fun _ => False) := by
    constructor
    · intro p hp
      exact hs p hp
    · intro ps z hRule hPrem
      obtain ⟨p, hp⟩ := hr ps z hRule
      exact hPrem p hp
  exact proof_closed hc h

def AvoidSeed {V : Type u} (s : Seeds V) (g : V) : Seeds V :=
  fun p => s p ∧ p ≠ g

def AvoidRule {V : Type u} (r : Rules V) (g : V) : Rules V :=
  fun ps q => r ps q ∧ q ≠ g ∧ g ∉ ps

def Independent {V : Type u} (s : Seeds V) (r : Rules V) (g p : V) : Prop :=
  Proof (AvoidSeed s g) (AvoidRule r g) p

theorem independent_excludes_goal {V : Type u} (s : Seeds V) (r : Rules V)
    (g p : V) (h : Independent s r g p) : p ≠ g := by
  have hc : Closed (AvoidSeed s g) (AvoidRule r g) (fun x => x ≠ g) := by
    exact ⟨fun _ hs => hs.2, fun _ _ hr _ => hr.2.1⟩
  exact proof_closed hc h

theorem independent_implies_proof {V : Type u} (s : Seeds V) (r : Rules V)
    (g p : V) (h : Independent s r g p) : Proof s r p := by
  exact proof_monotone (s := AvoidSeed s g) (r := AvoidRule r g)
    (fun _ hs => hs.1) (fun _ _ hr => hr.1) h

-- Exact obstruction to goal-avoiding support: a closed cut separating
-- the desired premise from the eligible seed set.
theorem independent_cut_exact {V : Type u} (s : Seeds V) (r : Rules V)
    (g p : V) :
    ¬ Independent s r g p ↔
      ∃ k : V → Prop, Closed (AvoidSeed s g) (AvoidRule r g) k ∧ ¬ k p :=
  nonproof_cut_exact (AvoidSeed s g) (AvoidRule r g) p

def IndependentFinal {V : Type u} (s : Seeds V) (r : Rules V) (g : V) : Prop :=
  ∃ ps, r ps g ∧ ∀ p, p ∈ ps → Independent s r g p

theorem independent_final_sound {V : Type u} (s : Seeds V) (r : Rules V)
    (g : V) (h : IndependentFinal s r g) : Proof s r g := by
  obtain ⟨ps, hr, hp⟩ := h
  exact Proof.fire hr (fun p hm => independent_implies_proof s r g p (hp p hm))

-- Classical exact criterion for failure of EVERY possible final rule.
theorem final_block_exact {V : Type u} (s : Seeds V) (r : Rules V) (g : V) :
    ¬ IndependentFinal s r g ↔
      ∀ ps, r ps g → ∃ p, p ∈ ps ∧ ¬ Independent s r g p := by
  classical
  constructor
  · intro hn ps hr
    apply Classical.byContradiction
    intro he
    apply hn
    refine ⟨ps, hr, ?_⟩
    intro p hp
    apply Classical.byContradiction
    intro hi
    exact he ⟨p, hp, hi⟩
  · rintro hb ⟨ps, hr, hp⟩
    obtain ⟨p, hm, hn⟩ := hb ps hr
    exact hn (hp p hm)

-- Semantic bridge: if seeds hold and every AND-rule is truth preserving
-- at an interpretation, every grounded conclusion holds there.
theorem semantic_sound {V : Type u} {s : Seeds V} {r : Rules V}
    (truth : V → Prop) (hs : ∀ p, s p → truth p)
    (hr : ∀ ps q, r ps q → (∀ p, p ∈ ps → truth p) → truth q)
    (q : V) (h : Proof s r q) : truth q :=
  proof_closed ⟨hs, hr⟩ h

-- Same cyclic rule graph; independent seed changes the verdict.
def loopRules : Rules Bool := fun ps q =>
  (ps = [false] ∧ q = true) ∨ (ps = [true] ∧ q = false)
def rootSeed : Seeds Bool := fun p => p = false
def emptySeed : Seeds Bool := fun _ => False

theorem loop_cycle : Cycle loopRules true := by
  apply Reach.join (q := false)
  · exact Reach.edge ⟨[true], Or.inr ⟨rfl, rfl⟩, by simp⟩
  · exact Reach.edge ⟨[false], Or.inl ⟨rfl, rfl⟩, by simp⟩

theorem loop_independent_final : IndependentFinal rootSeed loopRules true := by
  refine ⟨[false], Or.inl ⟨rfl, rfl⟩, ?_⟩
  intro p hp
  have he : p = false := by simpa using hp
  subst p
  exact Proof.seed ⟨rfl, by intro h; cases h⟩

theorem loop_unrooted : ¬ Proof emptySeed loopRules true := by
  apply no_sources_no_proof emptySeed loopRules
  · intro p h
    exact h
  · intro ps q hr
    rcases hr with h | h
    · exact ⟨false, by rw [h.1]; simp⟩
    · exact ⟨true, by rw [h.1]; simp⟩

theorem loop_unrooted_no_final : ¬ IndependentFinal emptySeed loopRules true :=
  fun h => loop_unrooted (independent_final_sound emptySeed loopRules true h)

theorem cycle_not_sufficient_for_block :
    Cycle loopRules true ∧ IndependentFinal rootSeed loopRules true :=
  ⟨loop_cycle, loop_independent_final⟩

-- A mere reachable path is not sufficient in a conjunctive rule graph.
def andRules : Rules Bool := fun ps q => ps = [false, true] ∧ q = true

theorem and_path : Reach andRules false true :=
  Reach.edge ⟨[false, true], ⟨rfl, rfl⟩, by simp⟩

theorem and_no_proof : ¬ Proof rootSeed andRules true := by
  intro h
  have hc : Closed rootSeed andRules (fun p => p = false) := by
    constructor
    · intro p hp
      exact hp
    · intro ps q hr hp
      have ht : true ∈ ps := by rw [hr.1]; simp
      have hf := hp true ht
      cases hf
  have hf := proof_closed hc h
  cases hf

theorem reach_not_grounded :
    Reach andRules false true ∧ rootSeed false ∧ ¬ Proof rootSeed andRules true :=
  ⟨and_path, rfl, and_no_proof⟩

#print axioms proof_closed
#print axioms proof_is_closed
#print axioms least_closed_exact
#print axioms nonproof_cut_exact
#print axioms proof_monotone
#print axioms mutual_cycle
#print axioms no_sources_no_proof
#print axioms independent_excludes_goal
#print axioms independent_implies_proof
#print axioms independent_cut_exact
#print axioms independent_final_sound
#print axioms final_block_exact
#print axioms semantic_sound
#print axioms loop_cycle
#print axioms loop_independent_final
#print axioms loop_unrooted
#print axioms loop_unrooted_no_final
#print axioms cycle_not_sufficient_for_block
#print axioms and_path
#print axioms and_no_proof
#print axioms reach_not_grounded
end OIT.RushbyZaltaPhaseIV
