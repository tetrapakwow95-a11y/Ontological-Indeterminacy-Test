/-!
De ente et essentia V: first cause, regress, and pure esse.
Source: De ente et essentia, chapter IV:
https://laydominicans.ca/aquinas/english/DeEnte%26Essentia.htm
C y x: causal dependence of x on y (a transitive abstraction).
D x: real distinction of essence and esse.
Root x: no incoming cause.
The root-existence premise is a first-order termination consequence,
not a formalization of full well-foundedness.
The identity reading of pure esse is a local reconstruction.
No temporal beginning is assumed.
-/
namespace DeEnteAudit05

def Root {X : Type} (C : X → X → Prop) (x : X) : Prop :=
  ∀ y, ¬ C y x

def Dependence {X : Type} (D : X → Prop) (C : X → X → Prop) : Prop :=
  ∀ x, D x → ∃ y, y ≠ x ∧ C y x

def IrreflexiveC {X : Type} (C : X → X → Prop) : Prop :=
  ∀ x, ¬ C x x

def TransitiveC {X : Type} (C : X → X → Prop) : Prop :=
  ∀ x y z, C x y → C y z → C x z

def UniversalRoot {X : Type} (C : X → X → Prop) (g : X) : Prop :=
  Root C g ∧ ∀ x, x ≠ g → C g x

theorem root_not_distinct {X : Type} {D : X → Prop}
    {C : X → X → Prop} (h : Dependence D C)
    {g : X} (hr : Root C g) : ¬ D g := by
  intro hd
  obtain ⟨y, _, hy⟩ := h g hd
  exact hr y hy

theorem root_pure {X Y : Type} {q e : X → Y} {C : X → X → Prop}
    (h : Dependence (fun x => q x ≠ e x) C)
    {g : X} (hr : Root C g) : q g = e g := by
  classical
  by_contra hn
  exact root_not_distinct h hr hn

theorem termination_suffices {X Y : Type} {q e : X → Y}
    {C : X → X → Prop}
    (h : Dependence (fun x => q x ≠ e x) C)
    (term : ∃ g, Root C g) : ∃ g, q g = e g := by
  obtain ⟨g, hg⟩ := term
  exact ⟨g, root_pure h hg⟩

def regressC (y x : Nat) : Prop := x < y

theorem regress_irreflexive : IrreflexiveC regressC := by
  intro x
  exact Nat.lt_irrefl x

theorem regress_transitive : TransitiveC regressC := by
  intro x y z hxy hyz
  exact Nat.lt_trans hyz hxy

theorem regress_dependence : Dependence (fun _ : Nat => True) regressC := by
  intro x _
  refine ⟨x + 1, ?_, Nat.lt_succ_self x⟩
  intro h
  have hh : x < x := h ▸ Nat.lt_succ_self x
  exact Nat.lt_irrefl x hh

theorem regress_no_root : ¬ ∃ g, Root regressC g := by
  intro h
  obtain ⟨g, hg⟩ := h
  exact hg (g + 1) (Nat.lt_succ_self g)

theorem regress_no_pure :
    ¬ ∃ x : Nat, (fun _ : Nat => false) x = (fun _ : Nat => true) x := by
  intro h
  obtain ⟨_, he⟩ := h
  exact Bool.noConfusion he

theorem regress_identity_dependence :
    Dependence (fun _ : Nat => false ≠ true) regressC := by
  intro x _
  exact regress_dependence x True.intro

def emptyC (_ _ : Bool) : Prop := False

theorem two_roots : Root emptyC false ∧ Root emptyC true := by
  constructor <;> intro y h <;> exact h

theorem no_universal_root : ¬ ∃ g, UniversalRoot emptyC g := by
  intro h
  obtain ⟨g, _, hg⟩ := h
  cases g with
  | false => exact hg true (by decide)
  | true => exact hg false (by decide)

theorem roots_not_universal :
    (∀ x : Bool, Root emptyC x) ∧ ¬ ∃ g, UniversalRoot emptyC g := by
  exact ⟨(fun _ _ h => h), no_universal_root⟩

theorem unique_root_and_coverage {X : Type} {C : X → X → Prop}
    {g : X} (hg : Root C g)
    (unique : ∀ r, Root C r → r = g)
    (cover : ∀ x, ∃ r, Root C r ∧ (r = x ∨ C r x)) :
    UniversalRoot C g := by
  refine ⟨hg, ?_⟩
  intro x hx
  obtain ⟨r, hr, h⟩ := cover x
  have he := unique r hr
  subst r
  rcases h with h | h
  · exact False.elim (hx h.symm)
  · exact h

end DeEnteAudit05

#print axioms DeEnteAudit05.root_not_distinct
#print axioms DeEnteAudit05.root_pure
#print axioms DeEnteAudit05.termination_suffices
#print axioms DeEnteAudit05.regress_irreflexive
#print axioms DeEnteAudit05.regress_transitive
#print axioms DeEnteAudit05.regress_dependence
#print axioms DeEnteAudit05.regress_no_root
#print axioms DeEnteAudit05.regress_no_pure
#print axioms DeEnteAudit05.regress_identity_dependence
#print axioms DeEnteAudit05.two_roots
#print axioms DeEnteAudit05.no_universal_root
#print axioms DeEnteAudit05.roots_not_universal
#print axioms DeEnteAudit05.unique_root_and_coverage
