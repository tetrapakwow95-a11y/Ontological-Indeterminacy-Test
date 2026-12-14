/-!
De ente et essentia IV: real distinction and extrinsic efficient causation.
Source: https://aquinasonline.com/on-being-and-essence-ch-4/
Chapter IV: causal alternatives, impossibility of self-production,
and inference to esse from another. Local FOL reconstruction.
D x: real distinction of essence and esse.
I x: efficient production of esse by intrinsic principles.
C y x: y efficiently causes the esse of x.
The coverage clause is restricted to the target class D.
The intrinsic-to-self clause explicates Aquinas's intermediate inference.
No temporal production or modal necessity is assumed.
-/
namespace DeEnteAudit04

def External {X : Type} (C : X → X → Prop) (x : X) : Prop :=
  ∃ y, y ≠ x ∧ C y x

def Coverage {X : Type} (D I : X → Prop) (C : X → X → Prop) : Prop :=
  ∀ x, D x → I x ∨ External C x

def IntrinsicBridge {X : Type} (I : X → Prop) (C : X → X → Prop) : Prop :=
  ∀ x, I x → C x x

def NoSelf {X : Type} (C : X → X → Prop) : Prop :=
  ∀ x, ¬ C x x

def Target {X : Type} (D : X → Prop) (C : X → X → Prop) : Prop :=
  ∀ x, D x → External C x

theorem no_intrinsic {X : Type} {I : X → Prop} {C : X → X → Prop}
    (h : IntrinsicBridge I C) (n : NoSelf C) : ∀ x, ¬ I x := by
  intro x hi
  exact n x (h x hi)

theorem argument_valid {X : Type} {D I : X → Prop} {C : X → X → Prop}
    (h : Coverage D I C) (b : IntrinsicBridge I C) (n : NoSelf C) :
    Target D C := by
  intro x hd
  rcases h x hd with hi | he
  · exact False.elim (no_intrinsic b n x hi)
  · exact he

theorem coverage_exact {X : Type} {D I : X → Prop} {C : X → X → Prop}
    (b : IntrinsicBridge I C) (n : NoSelf C) :
    Coverage D I C ↔ Target D C := by
  constructor
  · intro h
    exact argument_valid h b n
  · intro h x hd
    exact Or.inr (h x hd)

def distinct (x : Bool) : Prop := x = true
def noneI (_ : Bool) : Prop := False
def noneC (_ _ : Bool) : Prop := False
def externalC (y x : Bool) : Prop := y = false ∧ x = true
def selfC (y x : Bool) : Prop := y = true ∧ x = true

theorem none_irreflexive : NoSelf noneC := by
  intro x h
  exact h

theorem none_bridge : IntrinsicBridge noneI noneC := by
  intro x h
  exact h

theorem no_external : ¬ Target distinct noneC := by
  intro h
  obtain ⟨y, _, hc⟩ := h true rfl
  exact hc

-- Omit coverage: a really distinct object with no cause.
theorem coverage_independent :
    IntrinsicBridge noneI noneC ∧ NoSelf noneC ∧
    ¬ Coverage distinct noneI noneC ∧ ¬ Target distinct noneC := by
  refine ⟨none_bridge, none_irreflexive, ?_, no_external⟩
  intro h
  exact no_external (argument_valid h none_bridge none_irreflexive)

-- Omit the intrinsic-to-self inference: coverage can be met intrinsically.
theorem bridge_independent :
    Coverage distinct distinct noneC ∧ NoSelf noneC ∧
    ¬ IntrinsicBridge distinct noneC ∧ ¬ Target distinct noneC := by
  refine ⟨?_, none_irreflexive, ?_, no_external⟩
  · intro x h
    exact Or.inl h
  · intro h
    exact h true rfl

-- Omit the prohibition of self-causation: a self-cause is not external.
theorem irreflexivity_independent :
    Coverage distinct distinct selfC ∧ IntrinsicBridge distinct selfC ∧
    ¬ NoSelf selfC ∧ ¬ Target distinct selfC := by
  constructor
  · intro x h
    exact Or.inl h
  constructor
  · intro x h
    exact ⟨h, h⟩
  constructor
  · intro h
    exact h true ⟨rfl, rfl⟩
  · intro h
    obtain ⟨y, hy, hc⟩ := h true rfl
    exact hy hc.1

-- All three premises are jointly satisfiable, nonvacuously.
theorem positive_certificate :
    Coverage distinct noneI externalC ∧
    IntrinsicBridge noneI externalC ∧ NoSelf externalC ∧
    Target distinct externalC ∧ (∃ x, distinct x) := by
  have ht : Target distinct externalC := by
    intro x hx
    change x = true at hx
    subst x
    exact ⟨false, (by decide), rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ht, ⟨true, rfl⟩⟩
  · intro x hx
    exact Or.inr (ht x hx)
  · intro x h
    exact False.elim h
  · intro x h
    have he : false = true := h.1.symm.trans h.2
    exact Bool.noConfusion he

end DeEnteAudit04

#print axioms DeEnteAudit04.no_intrinsic
#print axioms DeEnteAudit04.argument_valid
#print axioms DeEnteAudit04.coverage_exact
#print axioms DeEnteAudit04.none_irreflexive
#print axioms DeEnteAudit04.none_bridge
#print axioms DeEnteAudit04.no_external
#print axioms DeEnteAudit04.coverage_independent
#print axioms DeEnteAudit04.bridge_independent
#print axioms DeEnteAudit04.irreflexivity_independent
#print axioms DeEnteAudit04.positive_certificate
