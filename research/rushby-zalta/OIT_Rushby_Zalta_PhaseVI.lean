import Lean

/-!
Phase VI: semantic limits on independent support for the 2022 P2''.
Uses the unchanged relational definitions and auxiliary lemmas of Phase V,
repeated for standalone Lean verification. E is actual existence, not domain
membership. Invariance under changing E is not synonymous with epistemic
independence. A bridge equivalent to the conclusion under the structural
premises need not be epistemically circular. No claim of historical novelty.
-/
namespace OIT.RushbyZaltaPhaseVI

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

-- These operations change ONLY actual existence at maximal objects.
def EraseMax {D : Type u} (m : Model D) : Model D :=
  ⟨m.C, m.G, fun x => m.E x ∧ ¬ Maximal m x⟩
def FillMax {D : Type u} (m : Model D) : Model D :=
  ⟨m.C, m.G, fun x => m.E x ∨ Maximal m x⟩

def SameCore {D : Type u} (m n : Model D) : Prop :=
  (∀ x, m.C x ↔ n.C x) ∧ (∀ x y, m.G x y ↔ n.G x y)

def SameOffMax {D : Type u} (m n : Model D) : Prop :=
  ∀ x, ¬ Maximal m x → (m.E x ↔ n.E x)

def ELe {D : Type u} (m n : Model D) : Prop :=
  ∀ x, m.E x → n.E x

theorem erase_core {D : Type u} (m : Model D) : SameCore m (EraseMax m) :=
  ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
theorem fill_core {D : Type u} (m : Model D) : SameCore m (FillMax m) :=
  ⟨fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩

theorem erase_offmax {D : Type u} (m : Model D) : SameOffMax m (EraseMax m) := by
  intro x hx
  exact ⟨fun he => ⟨he, hx⟩, fun he => he.1⟩
theorem fill_offmax {D : Type u} (m : Model D) : SameOffMax m (FillMax m) := by
  intro x hx
  constructor
  · exact Or.inl
  · intro h
    rcases h with he | hm
    · exact he
    · exact False.elim (hx hm)

theorem erase_removes {D : Type u} (m : Model D) (x : D)
    (hx : Maximal m x) : ¬ (EraseMax m).E x :=
  fun h => h.2 hx
theorem fill_realizes {D : Type u} (m : Model D) (x : D)
    (hx : Maximal m x) : (FillMax m).E x := Or.inr hx

theorem erase_not_revised {D : Type u} (m : Model D) (h1 : P1 m) :
    ¬ P2double (EraseMax m) := by
  intro h
  obtain ⟨x, hx⟩ := h1
  exact erase_removes m x hx ((revised_exact (EraseMax m)).mp h x hx)

theorem erase_no_description {D : Type u} (m : Model D) :
    ¬ DescExists (EraseMax m) := by
  rintro ⟨x, hx, he, _⟩
  exact erase_removes m x hx he

theorem fill_revised {D : Type u} (m : Model D) : P2double (FillMax m) :=
  (revised_exact (FillMax m)).mpr (fun x hx => fill_realizes m x hx)

theorem fill_description {D : Type u} (m : Model D)
    (h1 : P1 m) (hc : Conn m) : DescExists (FillMax m) :=
  description_valid (FillMax m) h1 hc (fill_revised m)

-- Least existence extension on the fixed C,G structure satisfying P2''.
theorem fill_least {D : Type u} (m n : Model D)
    (hcore : SameCore m n) (he : ELe m n) (hr : RealMax n) :
    ELe (FillMax m) n := by
  intro x hx
  rcases hx with hex | hm
  · exact he x hex
  · apply hr x
    refine ⟨(hcore.1 x).mp hm.1, ?_⟩
    rintro ⟨y, hg, hy⟩
    exact hm.2 ⟨y, (hcore.2 y x).mpr hg, (hcore.1 y).mpr hy⟩

-- Greatest existence restriction that deletes all actual maximal objects.
theorem erase_greatest {D : Type u} (m n : Model D)
    (hcore : SameCore m n) (he : ELe n m)
    (hn : ∀ x, Maximal n x → ¬ n.E x) : ELe n (EraseMax m) := by
  intro x hx
  refine ⟨he x hx, ?_⟩
  intro hm
  apply hn x ?_ hx
  refine ⟨(hcore.1 x).mp hm.1, ?_⟩
  rintro ⟨y, hg, hy⟩
  exact hm.2 ⟨y, (hcore.2 y x).mpr hg, (hcore.1 y).mpr hy⟩

-- Structural evidence may be expressed by arbitrary predicates on models.
-- Invariance is an explicit semantic condition, not a claim about
-- the epistemic status of any real-world reason.
def CoreInvariant {D : Type u} (F : Model D → Prop) : Prop :=
  ∀ m n, SameCore m n → (F m ↔ F n)

def OffMaxInvariant {D : Type u} (F : Model D → Prop) : Prop :=
  ∀ m n, SameCore m n → SameOffMax m n → (F m ↔ F n)

def Entails {D : Type u} (F H : Model D → Prop) : Prop :=
  ∀ m, F m → H m

def Basis {D : Type u} (F : Model D → Prop) (m : Model D) : Prop :=
  P1 m ∧ Conn m ∧ F m

def Ind {D : Type u} (F H : Model D → Prop) : Prop :=
  (∃ m, F m ∧ H m) ∧ (∃ m, F m ∧ ¬ H m)

theorem core_implies_offmax_invariance {D : Type u} (F : Model D → Prop)
    (h : CoreInvariant F) : OffMaxInvariant F := by
  intro m n hc _
  exact h m n hc

-- Even evidence constraining existence away from the maximal objects
-- cannot determine the revised premise if it is invariant under both
-- changes at maximal objects.
theorem evidence_split {D : Type u} (F : Model D → Prop)
    (hi : OffMaxInvariant F) (hs : ∃ m, Basis F m) :
    Ind (Basis F) DescExists := by
  obtain ⟨m, h1, hc, hf⟩ := hs
  have hp := (hi m (FillMax m) (fill_core m) (fill_offmax m)).mp hf
  have hn := (hi m (EraseMax m) (erase_core m) (erase_offmax m)).mp hf
  exact ⟨⟨FillMax m, ⟨h1, hc, hp⟩, fill_description m h1 hc⟩,
    ⟨EraseMax m, ⟨h1, hc, hn⟩, erase_no_description m⟩⟩

theorem revised_support_exact {D : Type u} (F : Model D → Prop) :
    Entails (Basis F) P2double ↔ Entails (Basis F) DescExists := by
  constructor
  · intro h m hm
    exact description_valid m hm.1 hm.2.1 (h m hm)
  · intro h m hm
    exact description_implies_revised m (h m hm)

theorem support_breaks_erasure {D : Type u} (F : Model D → Prop)
    (h : Entails (Basis F) DescExists) (m : Model D) (hm : Basis F m) :
    ¬ F (EraseMax m) := by
  intro hf
  exact erase_no_description m (h (EraseMax m) ⟨hm.1, hm.2.1, hf⟩)

theorem nonvacuous_support_not_invariant {D : Type u} (F : Model D → Prop)
    (hs : ∃ m, Basis F m) (h : Entails (Basis F) DescExists) :
    ¬ OffMaxInvariant F := by
  intro hi
  obtain ⟨m, hm, hn⟩ := (evidence_split F hi hs).2
  exact hn (h m hm)

-- A meaningful alternative formulation: every conceivable object
-- has an actually existing conceivable weak upper bound. This is
-- a candidate bridge, NOT an independently justified premise.
def UpperBoundBridge {D : Type u} (m : Model D) : Prop :=
  ∀ x, m.C x → ∃ y, m.C y ∧ m.E y ∧ (y = x ∨ m.G y x)

theorem upper_bridge_implies_revised {D : Type u} (m : Model D)
    (hb : UpperBoundBridge m) : P2double m := by
  apply (revised_exact m).mpr
  intro x hx
  obtain ⟨y, hy, he, hg⟩ := hb x hx.1
  rcases hg with h | h
  · rw [h] at he
    exact he
  · exact False.elim (hx.2 ⟨y, h, hy⟩)

theorem revised_implies_upper_bridge {D : Type u} (m : Model D)
    (h1 : P1 m) (hc : Conn m) (hr : P2double m) : UpperBoundBridge m := by
  obtain ⟨z, hz⟩ := h1
  have he := (revised_exact m).mp hr z hz
  intro x hx
  refine ⟨z, hz.1, he, ?_⟩
  rcases hc z x with h | h | h
  · exact Or.inr h
  · exact False.elim (hz.2 ⟨x, h, hx⟩)
  · exact Or.inl h

theorem upper_bridge_exact {D : Type u} (m : Model D)
    (h1 : P1 m) (hc : Conn m) : UpperBoundBridge m ↔ P2double m :=
  ⟨upper_bridge_implies_revised m, revised_implies_upper_bridge m h1 hc⟩

theorem upper_bridge_goal_exact {D : Type u} (m : Model D)
    (h1 : P1 m) (hc : Conn m) : UpperBoundBridge m ↔ DescExists m :=
  (upper_bridge_exact m h1 hc).trans (revised_strict_relative m h1 hc)

#print axioms erase_core
#print axioms fill_core
#print axioms erase_offmax
#print axioms fill_offmax
#print axioms erase_removes
#print axioms fill_realizes
#print axioms erase_not_revised
#print axioms erase_no_description
#print axioms fill_revised
#print axioms fill_description
#print axioms fill_least
#print axioms erase_greatest
#print axioms core_implies_offmax_invariance
#print axioms evidence_split
#print axioms revised_support_exact
#print axioms support_breaks_erasure
#print axioms nonvacuous_support_not_invariant
#print axioms upper_bridge_implies_revised
#print axioms revised_implies_upper_bridge
#print axioms upper_bridge_exact
#print axioms upper_bridge_goal_exact
end OIT.RushbyZaltaPhaseVI
