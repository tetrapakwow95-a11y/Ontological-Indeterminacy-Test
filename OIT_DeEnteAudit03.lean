/-!
De ente et essentia III: chapter IV, the phoenix argument.
Source: https://sourcebooks.fordham.edu/basis/aquinas-esse.asp
U: understanding a quiddity without knowing whether it exists.
N: esse is not included in the understood content of that quiddity.
C: real composition of quiddity and esse.
q, e: abstract denotations of the respective metaphysical principles.
g: designated exception; existence and uniqueness of such an exception
are granted here, not proved.
The source explicitly links N to composition. U -> N is isolated as
a reconstruction of the epistemic-to-conceptual transition, not as a
quotation. The predicates are primitive; no modal or epistemic logic.
The models test the weakened relational reconstruction, not all Thomism.
-/
namespace DeEnteAudit03

structure Base {X Y : Type} (g : X) (q e : X → Y)
    (U N C : X → Prop) : Prop where
  understanding : ∀ x, x ≠ g → U x
  conceptualComposition : ∀ x, N x → C x
  compositionDistinct : ∀ x, C x → q x ≠ e x
  exceptionIdentity : q g = e g

def Target {X Y : Type} (g : X) (q e : X → Y) : Prop :=
  ∀ x, x ≠ g → q x ≠ e x

def grasp (x : Bool) : Prop := x = true
def empty (_ : Bool) : Prop := False
def essence (_ : Bool) : Bool := false
def esse (b x : Bool) : Bool := b && x

theorem grasp_nonexception : ∀ x : Bool, x ≠ false → grasp x := by
  intro x h
  cases x with
  | false => exact False.elim (h rfl)
  | true => rfl

theorem positive_base :
    Base false essence (esse true) grasp grasp grasp := by
  constructor
  · exact grasp_nonexception
  · intro x h
    exact h
  · intro x h
    change x = true at h
    subst x
    decide
  · rfl

theorem negative_base :
    Base false essence (esse false) grasp empty empty := by
  constructor
  · exact grasp_nonexception
  · intro x h
    exact h
  · intro x h
    exact False.elim h
  · rfl

theorem positive_target : Target false essence (esse true) := by
  intro x h
  have hx : x = true := grasp_nonexception x h
  subst x
  decide

theorem negative_target : ¬ Target false essence (esse false) := by
  intro h
  exact h true (by decide) rfl

theorem positive_certificate :
    Base false essence (esse true) grasp grasp grasp ∧
    Target false essence (esse true) :=
  ⟨positive_base, positive_target⟩

theorem negative_certificate :
    Base false essence (esse false) grasp empty empty ∧
    ¬ Target false essence (esse false) :=
  ⟨negative_base, negative_target⟩

theorem bridge_suffices {X Y : Type} {g : X} {q e : X → Y}
    {U N C : X → Prop} (h : Base g q e U N C)
    (bridge : ∀ x, x ≠ g → U x → N x) :
    Target g q e := by
  intro x hx
  exact h.compositionDistinct x
    (h.conceptualComposition x (bridge x hx (h.understanding x hx)))

theorem bridge_compatible :
    Base false essence (esse true) grasp grasp grasp ∧
    (∀ x, x ≠ false → grasp x → grasp x) ∧
    Target false essence (esse true) :=
  ⟨positive_base, (fun _ _ h => h), positive_target⟩

end DeEnteAudit03

#print axioms DeEnteAudit03.grasp_nonexception
#print axioms DeEnteAudit03.positive_base
#print axioms DeEnteAudit03.negative_base
#print axioms DeEnteAudit03.positive_target
#print axioms DeEnteAudit03.negative_target
#print axioms DeEnteAudit03.positive_certificate
#print axioms DeEnteAudit03.negative_certificate
#print axioms DeEnteAudit03.bridge_suffices
#print axioms DeEnteAudit03.bridge_compatible
