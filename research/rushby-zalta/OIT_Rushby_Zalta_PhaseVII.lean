import Lean

/-!
Phase VII: local description-axiom fidelity audit. Sources: Oppenheimer & Zalta
1991, pp. 6–7 (preprint), and 2022, pp. 4–5, 11–16 (preprint);
Rushby 2022 addendum, pp. 4–6. Only the atomic instances used in the
argument are represented. No full free-logic completeness or translation
of arbitrary nested descriptions is asserted. Lean quantification over
predicates here is metalanguage, not higher-order object logic.
-/
namespace OIT.RushbyZaltaPhaseVII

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

-- Russellian description axiom (1991, pp. 6-7; 2011, pp. 3-4).
-- Den p x is a functional partial denotation relation. An atomic
-- occurrence of the description is true iff its unique denotatum
-- satisfies the corresponding atomic predicate. This is a local
-- semantic interpretation, not a full syntactic free-logic calculus.
def Den {D : Type u} (p : D → Prop) (x : D) : Prop :=
  p x ∧ ∀ y, p y → y = x
def Atom {D : Type u} (p a : D → Prop) : Prop :=
  ∃ x, Den p x ∧ a x

theorem den_functional {D : Type u} (p : D → Prop) (x y : D)
    (hx : Den p x) (hy : Den p y) : y = x :=
  hx.2 y hy.1

theorem atom_at_denotation {D : Type u} (p a : D → Prop) (x : D)
    (hx : Den p x) : Atom p a ↔ a x := by
  constructor
  · rintro ⟨y, hy, ha⟩
    rw [den_functional p x y hx hy] at ha
    exact ha
  · intro ha
    exact ⟨x, hx, ha⟩

theorem nondenoting_atom_false {D : Type u} (p a : D → Prop)
    (h : ¬ ∃ x, Den p x) : ¬ Atom p a := by
  rintro ⟨x, hx, _⟩
  exact h ⟨x, hx⟩

theorem description_theorem_one {D : Type u} (p : D → Prop)
    (h : ∃ x, Den p x) : ∃ y, Atom p (fun x => y = x) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, x, hx, rfl⟩

theorem description_theorem_two {D : Type u} (p : D → Prop)
    (h : ∃ y, Atom p (fun x => y = x)) : Atom p p := by
  obtain ⟨y, x, hx, _⟩ := h
  exact ⟨x, hx, hx.1⟩

-- The two relevant atomic instances of the original description axiom.
def DescE {D : Type u} (m : Model D) : Prop := Atom (Maximal m) m.E
def DescG {D : Type u} (m : Model D) (y : D) : Prop :=
  Atom (Maximal m) (fun x => m.G y x)
def OldP2 {D : Type u} (m : Model D) : Prop :=
  ¬ DescE m → ∃ y, DescG m y ∧ m.C y
def GodDef {D : Type u} (m : Model D) (g : D) : Prop :=
  Atom (Maximal m) (fun x => g = x)

theorem desc_bridge {D : Type u} (m : Model D) : DescE m ↔ DescExists m := by
  constructor
  · rintro ⟨x, hx, he⟩
    exact ⟨x, hx.1, he, hx.2⟩
  · rintro ⟨x, hx, he, hu⟩
    exact ⟨x, ⟨hx, hu⟩, he⟩

theorem desc_greater_impossible {D : Type u} (m : Model D) :
    ¬ ∃ y, DescG m y ∧ m.C y := by
  rintro ⟨y, ⟨x, hx, hg⟩, hy⟩
  exact hx.1.2 ⟨y, hg, hy⟩

-- Reproduction of the known 2011/Garbacz equivalence, NOT novelty.
theorem old_exact {D : Type u} (m : Model D) : OldP2 m ↔ DescE m := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro hn
    exact desc_greater_impossible m (h hn)
  · intro h hn
    exact False.elim (hn h)

theorem old_implies_revised {D : Type u} (m : Model D) :
    OldP2 m → P2double m :=
  fun h => description_implies_revised m ((desc_bridge m).mp ((old_exact m).mp h))

theorem revised_relative_old {D : Type u} (m : Model D)
    (h1 : P1 m) (hc : Conn m) : P2double m ↔ OldP2 m :=
  (revised_strict_relative m h1 hc).trans
    ((desc_bridge m).symm.trans (old_exact m).symm)

theorem revised_relative_desc {D : Type u} (m : Model D)
    (h1 : P1 m) (hc : Conn m) : P2double m ↔ DescE m :=
  (revised_strict_relative m h1 hc).trans (desc_bridge m).symm

theorem god_def_identification {D : Type u} (m : Model D) (g : D) :
    GodDef m g ↔ Den (Maximal m) g := by
  constructor
  · rintro ⟨x, hx, he⟩
    rw [he]
    exact hx
  · intro h
    exact ⟨g, h, rfl⟩

theorem god_transfer {D : Type u} (m : Model D) (g : D) (h : GodDef m g) :
    DescE m ↔ m.E g :=
  atom_at_denotation (Maximal m) m.E g ((god_def_identification m g).mp h)

theorem revised_relative_named {D : Type u} (m : Model D) (g : D)
    (h : GodDef m g) : P2double m ↔ m.E g := by
  have hg := (god_def_identification m g).mp h
  constructor
  · intro hr
    exact (revised_exact m).mp hr g hg.1
  · intro he
    apply (revised_exact m).mpr
    intro x hx
    rw [hg.2 x hx]
    exact he

-- Stronger robust split: both models have a nonempty actual-existence
-- extension, the same nonempty domain, a strict total greater relation,
-- identical C and G, and the SAME well-defined description denotatum.
-- The lower object is actual in both; only the maximal one's E differs.
def lowOnly : Model Bool :=
  ⟨fun _ => True, fun y x => y = true ∧ x = false, fun x => x = false⟩
def bothActual : Model Bool :=
  ⟨fun _ => True, fun y x => y = true ∧ x = false, fun _ => True⟩

theorem low_conn : Conn lowOnly := by
  intro x y
  cases x <;> cases y
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inr rfl)

theorem low_top : Maximal lowOnly true := by
  refine ⟨True.intro, ?_⟩
  rintro ⟨y, hy, _⟩
  have h : true = false := hy.2
  cases h

theorem low_den : Den (Maximal lowOnly) true :=
  ⟨low_top, fun y hy => conn_unique lowOnly low_conn true y low_top hy⟩

theorem both_den : Den (Maximal bothActual) true := low_den

theorem low_not_desc : ¬ DescE lowOnly := by
  intro h
  have he := (atom_at_denotation (Maximal lowOnly) lowOnly.E true low_den).mp h
  change true = false at he
  cases he

theorem both_desc : DescE bothActual :=
  (atom_at_denotation (Maximal bothActual) bothActual.E true both_den).mpr True.intro

theorem low_not_revised : ¬ P2double lowOnly := by
  intro h
  exact low_not_desc ((revised_relative_desc lowOnly ⟨true, low_top⟩ low_conn).mp h)

theorem both_revised : P2double bothActual :=
  (revised_exact bothActual).mpr (fun _ _ => True.intro)

theorem robust_split :
    (P1 lowOnly ∧ Conn lowOnly ∧ GodDef lowOnly true ∧
      lowOnly.E false ∧ ¬ DescE lowOnly ∧ ¬ P2double lowOnly) ∧
    (P1 bothActual ∧ Conn bothActual ∧ GodDef bothActual true ∧
      bothActual.E false ∧ DescE bothActual ∧ P2double bothActual) := by
  exact ⟨⟨⟨true, low_top⟩, low_conn,
      (god_def_identification lowOnly true).mpr low_den, rfl, low_not_desc,
      low_not_revised⟩,
    ⟨⟨true, low_top⟩, low_conn,
      (god_def_identification bothActual true).mpr both_den, True.intro,
      both_desc, both_revised⟩⟩

theorem robust_same_structure :
    (∀ x, lowOnly.C x ↔ bothActual.C x) ∧
    (∀ x y, lowOnly.G x y ↔ bothActual.G x y) ∧
    (∀ x, Den (Maximal lowOnly) x ↔ Den (Maximal bothActual) x) ∧
    (∀ x, x ≠ true → (lowOnly.E x ↔ bothActual.E x)) := by
  refine ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => Iff.rfl, ?_⟩
  intro x hx
  cases x
  · exact ⟨fun _ => True.intro, fun _ => rfl⟩
  · exact False.elim (hx rfl)

-- Nonredundancy of the meaning postulate is about the description
-- conclusion, not the weaker apparent existential conclusion.
theorem apparent_without_conn {D : Type u} (m : Model D)
    (h1 : P1 m) (hr : P2double m) : Apparent m :=
  apparent_valid m h1 hr

#print axioms den_functional
#print axioms atom_at_denotation
#print axioms nondenoting_atom_false
#print axioms description_theorem_one
#print axioms description_theorem_two
#print axioms desc_bridge
#print axioms desc_greater_impossible
#print axioms old_exact
#print axioms old_implies_revised
#print axioms revised_relative_old
#print axioms revised_relative_desc
#print axioms god_def_identification
#print axioms god_transfer
#print axioms revised_relative_named
#print axioms low_conn
#print axioms low_top
#print axioms low_den
#print axioms both_den
#print axioms low_not_desc
#print axioms both_desc
#print axioms low_not_revised
#print axioms both_revised
#print axioms robust_split
#print axioms robust_same_structure
#print axioms apparent_without_conn
end OIT.RushbyZaltaPhaseVII
