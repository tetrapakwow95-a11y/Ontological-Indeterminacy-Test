import Lean

/-!
Phase V: Oppenheimer & Zalta, On Anselm's Ontological Argument in
Proslogion II (2022), preprint pp. 13–16, especially P2''.
https://peoppenheimer.org/papers/ontological-2020.pdf

Relational classical FOL reconstruction, not the full free logic.
E is a separate existence predicate; quantification does not imply E.
DescExists encodes the intermediate claim that the unique maximal
conceivable object exists. NamedGoal is distinct; Maximal m g together
with uniqueness is the relational surrogate for identification.
The strict relative equivalences do not establish epistemic circularity.
-/
namespace OIT.RushbyZaltaPhaseV

universe u
structure Model (D : Type u) where
  C : D → Prop
  G : D → D → Prop
  E : D → Prop

def Greater {D : Type u} (m : Model D) (x : D) : Prop :=
  ∃ y, m.G y x ∧ m.C y

def Maximal {D : Type u} (m : Model D) (x : D) : Prop :=
  m.C x ∧ ¬ Greater m x

def P1 {D : Type u} (m : Model D) : Prop := ∃ x, Maximal m x
def Conn {D : Type u} (m : Model D) : Prop :=
  ∀ x y, m.G x y ∨ m.G y x ∨ x = y
def P2prime {D : Type u} (m : Model D) : Prop :=
  ∀ x, ¬ m.E x → Greater m x
def P2double {D : Type u} (m : Model D) : Prop :=
  ∀ x, (Maximal m x ∧ ¬ m.E x) → Greater m x
def RealMax {D : Type u} (m : Model D) : Prop :=
  ∀ x, Maximal m x → m.E x
def Apparent {D : Type u} (m : Model D) : Prop :=
  ∃ x, Maximal m x ∧ m.E x
def DescExists {D : Type u} (m : Model D) : Prop :=
  ∃ x, Maximal m x ∧ m.E x ∧ ∀ y, Maximal m y → y = x
def NamedGoal {D : Type u} (m : Model D) (g : D) : Prop := m.E g

theorem revised_exact {D : Type u} (m : Model D) :
    P2double m ↔ RealMax m := by
  classical
  constructor
  · intro h x hx
    apply Classical.byContradiction
    intro hn
    exact hx.2 (h x ⟨hx, hn⟩)
  · intro h x hx
    exact False.elim (hx.2 (h x hx.1))

theorem prime_implies_double {D : Type u} (m : Model D) :
    P2prime m → P2double m := by
  intro h x hx
  exact h x hx.2

theorem conn_unique {D : Type u} (m : Model D) (hc : Conn m)
    (x y : D) (hx : Maximal m x) (hy : Maximal m y) : y = x := by
  rcases hc x y with h | h | h
  · exact False.elim (hy.2 ⟨x, h, hx.1⟩)
  · exact False.elim (hx.2 ⟨y, h, hy.1⟩)
  · exact h.symm

theorem apparent_valid {D : Type u} (m : Model D)
    (h1 : P1 m) (h2 : P2double m) : Apparent m := by
  obtain ⟨x, hx⟩ := h1
  exact ⟨x, hx, (revised_exact m).mp h2 x hx⟩

theorem description_valid {D : Type u} (m : Model D)
    (h1 : P1 m) (hc : Conn m) (h2 : P2double m) : DescExists m := by
  obtain ⟨x, hx, he⟩ := apparent_valid m h1 h2
  exact ⟨x, hx, he, fun y hy => conn_unique m hc x y hx hy⟩

theorem description_implies_revised {D : Type u} (m : Model D) :
    DescExists m → P2double m := by
  rintro ⟨x, hx, he, hu⟩
  apply (revised_exact m).mpr
  intro y hy
  rw [hu y hy]
  exact he

theorem revised_strict_relative {D : Type u} (m : Model D)
    (h1 : P1 m) (hc : Conn m) :
    P2double m ↔ DescExists m :=
  ⟨description_valid m h1 hc, description_implies_revised m⟩

theorem first_strict_relative {D : Type u} (m : Model D)
    (hc : Conn m) (h2 : P2double m) :
    P1 m ↔ DescExists m := by
  constructor
  · intro h1
    exact description_valid m h1 hc h2
  · rintro ⟨x, hx, _, _⟩
    exact ⟨x, hx⟩

theorem named_with_identification {D : Type u} (m : Model D)
    (g : D) (hg : Maximal m g) (hc : Conn m) :
    P2double m ↔ NamedGoal m g := by
  constructor
  · intro h
    exact (revised_exact m).mp h g hg
  · intro h
    apply (revised_exact m).mpr
    intro x hx
    rw [conn_unique m hc g x hg hx]
    exact h

-- Nonempty domains in all finite countermodels.
def noMax : Model Unit := ⟨fun _ => False, fun _ _ => False, fun _ => False⟩
def oneReal : Model Unit := ⟨fun _ => True, fun _ _ => False, fun _ => True⟩
def oneUnreal : Model Unit := ⟨fun _ => True, fun _ _ => False, fun _ => False⟩
def twoReal : Model Bool := ⟨fun _ => True, fun _ _ => False, fun _ => True⟩
def uniqueUnconnected : Model Bool :=
  ⟨fun x => x = true, fun _ _ => False, fun x => x = true⟩
def ordered : Model Bool :=
  ⟨fun _ => True, fun y x => y = true ∧ x = false, fun x => x = true⟩

theorem unit_conn (m : Model Unit) : Conn m := by
  intro x y
  cases x
  cases y
  exact Or.inr (Or.inr rfl)

theorem noMax_revised : P2double noMax := by
  intro x hx
  exact False.elim hx.1.1

theorem noMax_no_description : ¬ DescExists noMax := by
  rintro ⟨x, hx, _, _⟩
  exact hx.1

theorem real_p1 : P1 oneReal := by
  refine ⟨(), True.intro, ?_⟩
  rintro ⟨y, hy, _⟩
  exact hy

theorem real_revised : P2double oneReal :=
  (revised_exact oneReal).mpr (fun _ _ => True.intro)

theorem real_description : DescExists oneReal :=
  description_valid oneReal real_p1 (unit_conn oneReal) real_revised

theorem unreal_p1 : P1 oneUnreal := by
  refine ⟨(), True.intro, ?_⟩
  rintro ⟨y, hy, _⟩
  exact hy

theorem unreal_no_description : ¬ DescExists oneUnreal := by
  rintro ⟨x, _, he, _⟩
  exact he

theorem two_max (x : Bool) : Maximal twoReal x := by
  refine ⟨True.intro, ?_⟩
  rintro ⟨y, hy, _⟩
  exact hy

theorem two_p1 : P1 twoReal := ⟨true, two_max true⟩
theorem two_revised : P2double twoReal :=
  (revised_exact twoReal).mpr (fun _ _ => True.intro)

theorem two_no_description : ¬ DescExists twoReal := by
  rintro ⟨x, hx, he, hu⟩
  have h : true = false := (hu true (two_max true)).trans
    (hu false (two_max false)).symm
  cases h

-- Reproduce the nonredundancy assertion for the INTERMEDIATE goal.
theorem omit_p1 : Conn noMax ∧ P2double noMax ∧ ¬ DescExists noMax :=
  ⟨unit_conn noMax, noMax_revised, noMax_no_description⟩
theorem omit_p2 : P1 oneUnreal ∧ Conn oneUnreal ∧ ¬ DescExists oneUnreal :=
  ⟨unreal_p1, unit_conn oneUnreal, unreal_no_description⟩
theorem omit_conn : P1 twoReal ∧ P2double twoReal ∧ ¬ DescExists twoReal :=
  ⟨two_p1, two_revised, two_no_description⟩

-- Same structural basis, opposite truth values of the intermediate goal.
theorem structural_split :
    (P1 oneReal ∧ Conn oneReal ∧ DescExists oneReal) ∧
    (P1 oneUnreal ∧ Conn oneUnreal ∧ ¬ DescExists oneUnreal) :=
  ⟨⟨real_p1, unit_conn oneReal, real_description⟩, omit_p2⟩

-- P2'' is strictly weaker than P2' (a nonconceivable nonexisting object
-- need not have any conceivable greater object).
theorem strict_weakening :
    P2double uniqueUnconnected ∧ ¬ P2prime uniqueUnconnected := by
  constructor
  · apply (revised_exact uniqueUnconnected).mpr
    intro x hx
    exact hx.1
  · intro h
    have hn : ¬ uniqueUnconnected.E false := by
      intro he
      change false = true at he
      cases he
    obtain ⟨y, hy, _⟩ := h false hn
    exact hy

-- Connectedness is sufficient, not necessary, for the unique description.
theorem unique_without_conn :
    DescExists uniqueUnconnected ∧ ¬ Conn uniqueUnconnected := by
  constructor
  · refine ⟨true, ⟨rfl, ?_⟩, rfl, ?_⟩
    · rintro ⟨y, hy, _⟩
      exact hy
    · intro y hy
      exact hy.1
  · intro hc
    rcases hc true false with h | h | h
    · exact h
    · exact h
    · cases h

theorem ordered_conn : Conn ordered := by
  intro x y
  cases x <;> cases y
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr rfl)

theorem ordered_top : Maximal ordered true := by
  refine ⟨True.intro, ?_⟩
  rintro ⟨y, hy, _⟩
  have h : true = false := hy.2
  cases h

theorem ordered_revised : P2double ordered := by
  apply (revised_exact ordered).mpr
  intro x hx
  exact conn_unique ordered ordered_conn true x ordered_top hx

-- Even full structural and revised premises do not imply E(g) when
-- the constant g is not identified with the unique maximal object.
theorem name_not_automatic :
    P1 ordered ∧ Conn ordered ∧ P2double ordered ∧
      DescExists ordered ∧ ¬ NamedGoal ordered false := by
  refine ⟨⟨true, ordered_top⟩, ordered_conn, ordered_revised,
    description_valid ordered ⟨true, ordered_top⟩ ordered_conn ordered_revised, ?_⟩
  intro h
  change false = true at h
  cases h

#print axioms revised_exact
#print axioms prime_implies_double
#print axioms conn_unique
#print axioms apparent_valid
#print axioms description_valid
#print axioms description_implies_revised
#print axioms revised_strict_relative
#print axioms first_strict_relative
#print axioms named_with_identification
#print axioms unit_conn
#print axioms noMax_revised
#print axioms noMax_no_description
#print axioms real_p1
#print axioms real_revised
#print axioms real_description
#print axioms unreal_p1
#print axioms unreal_no_description
#print axioms two_max
#print axioms two_p1
#print axioms two_revised
#print axioms two_no_description
#print axioms omit_p1
#print axioms omit_p2
#print axioms omit_conn
#print axioms structural_split
#print axioms strict_weakening
#print axioms unique_without_conn
#print axioms ordered_conn
#print axioms ordered_top
#print axioms ordered_revised
#print axioms name_not_automatic
end OIT.RushbyZaltaPhaseV
