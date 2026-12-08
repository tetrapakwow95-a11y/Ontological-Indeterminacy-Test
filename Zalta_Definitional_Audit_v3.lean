import Lean

/- Draft for Lean 4. Not kernel-checked in the preparation environment.
   This is a semantic shallow embedding of the guarded relational fragment,
   not a formalization of the complete original free logic. -/
namespace ZaltaAudit

universe u
variable {α : Type u}

def Above (C : α → Prop) (G : α → α → Prop) (x : α) : Prop :=
  ∃ y, G y x ∧ C y

def Maximal (C : α → Prop) (G : α → α → Prop) (x : α) : Prop :=
  C x ∧ ¬ Above C G x

def UniqueMax (C : α → Prop) (G : α → α → Prop) (x : α) : Prop :=
  Maximal C G x ∧ ∀ y, Maximal C G y → y = x

def H (C E : α → Prop) (G : α → α → Prop) : Prop :=
  ∃ x, UniqueMax C G x ∧ E x

-- Atomic formula containing the description is false when it fails to denote.
def DescAbove (C : α → Prop) (G : α → α → Prop) : Prop :=
  ∃ x, UniqueMax C G x ∧ Above C G x

def P2 (C E : α → Prop) (G : α → α → Prop) : Prop :=
  ¬ H C E G → DescAbove C G

def P2prime (C E : α → Prop) (G : α → α → Prop) : Prop :=
  ∀ x, ¬ E x → Above C G x

def P2double (C E : α → Prop) (G : α → α → Prop) : Prop :=
  ∀ x, (Maximal C G x ∧ ¬ E x) → Above C G x

def Connected (G : α → α → Prop) : Prop :=
  ∀ x y, G x y ∨ G y x ∨ x = y

variable (C E : α → Prop) (G : α → α → Prop)

theorem descAbove_impossible : ¬ DescAbove C G := by
  intro h
  obtain ⟨x, hx, ha⟩ := h
  exact hx.1.2 ha

theorem p2_iff_h : P2 C E G ↔ H C E G := by
  classical
  constructor
  · intro p
    exact Classical.byContradiction (fun h => descAbove_impossible C G (p h))
  · intro h nh
    exact False.elim (nh h)

theorem p2double_iff_all : P2double C E G ↔ ∀ x, Maximal C G x → E x := by
  classical
  constructor
  · intro p x hx
    exact Classical.byContradiction (fun h => hx.2 (p x ⟨hx, h⟩))
  · intro p x hx
    exact False.elim (hx.2 (p x hx.1))

theorem connected_unique (k : Connected G) (a : ∃ x, Maximal C G x) :
    ∃ x, UniqueMax C G x := by
  obtain ⟨x, hx⟩ := a
  refine ⟨x, hx, ?_⟩
  intro y hy
  rcases k y x with h | h | h
  · exact False.elim (hx.2 ⟨y, h, hy.1⟩)
  · exact False.elim (hy.2 ⟨x, h, hx.1⟩)
  · exact h

theorem h_iff_named {g : α} (d : UniqueMax C G g) : H C E G ↔ E g := by
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := h
    have eq : x = g := d.2 x hx.1
    exact eq ▸ he
  · intro h
    exact ⟨g, d, h⟩

theorem strict_original {g : α} (d : UniqueMax C G g) : P2 C E G ↔ E g :=
  (p2_iff_h C E G).trans (h_iff_named C E G d)

theorem strict_revised {g : α} (d : UniqueMax C G g) : P2double C E G ↔ E g := by
  rw [p2double_iff_all C E G]
  constructor
  · intro h
    exact h g d.1
  · intro he x hx
    have eq : x = g := d.2 x hx
    exact eq.symm ▸ he

theorem p2_implies_p2double (p : P2 C E G) : P2double C E G := by
  obtain ⟨g, d, he⟩ := (p2_iff_h C E G).mp p
  exact (strict_revised C E G d).mpr he

theorem p2_unique_extension (p : P2 C E G) :
    ∃ g, UniqueMax C G g ∧ ∀ h, UniqueMax C G h → h = g := by
  obtain ⟨g, d, _⟩ := (p2_iff_h C E G).mp p
  exact ⟨g, d, fun h dh => d.2 h dh.1⟩

-- Semantic projection for a proposition F whose interpretation does not use g.
theorem conservative_projection (F : Prop) (p : P2 C E G) :
    (∀ g, UniqueMax C G g → F) ↔ F := by
  obtain ⟨g, d, _⟩ := p2_unique_extension C E G p
  exact ⟨fun h => h g d, fun h _ _ => h⟩

-- On a fixed C/G/g structure, the two existence interpretations disagree.
theorem paired_expansions {g : α} (d : UniqueMax C G g) :
    P2 C (fun _ => True) G ∧ ¬ P2 C (fun _ => False) G ∧
    P2double C (fun _ => True) G ∧ ¬ P2double C (fun _ => False) G := by
  refine ⟨(strict_original C (fun _ => True) G d).mpr trivial, ?_,
          (strict_revised C (fun _ => True) G d).mpr trivial, ?_⟩
  · intro h
    exact (strict_original C (fun _ => False) G d).mp h
  · intro h
    exact (strict_revised C (fun _ => False) G d).mp h

-- Abstract barrier: a deductive justification of P from J, with background D,
-- also suffices for Q when P and Q are equivalent relative to D.
theorem justification_transfer (D P Q J : Prop) (eqv : D → (P ↔ Q)) :
    (D → J → P) ↔ (D → J → Q) := by
  constructor
  · intro h d j
    exact (eqv d).mp (h d j)
  · intro h d j
    exact (eqv d).mpr (h d j)

#print axioms p2_iff_h
#print axioms p2double_iff_all
#print axioms connected_unique
#print axioms strict_original
#print axioms strict_revised
#print axioms p2_implies_p2double
#print axioms p2_unique_extension
#print axioms conservative_projection
#print axioms paired_expansions
#print axioms justification_transfer

-- U: the exact admissibility condition for introducing a fresh name.
def Denotes (C : α → Prop) (G : α → α → Prop) : Prop :=
  ∃ x, UniqueMax C G x

-- A fixed structure has an expansion satisfying P2 exactly when it has
-- a unique maximal conceivable object. No such restriction for P2''.
theorem original_structural_projection :
    (∃ e : α → Prop, P2 C e G) ↔ Denotes C G := by
  constructor
  · intro h
    obtain ⟨e, p⟩ := h
    obtain ⟨x, d, _⟩ := (p2_iff_h C e G).mp p
    exact ⟨x, d⟩
  · intro h
    obtain ⟨x, d⟩ := h
    exact ⟨fun _ => True, (p2_iff_h C (fun _ => True) G).mpr ⟨x, d, trivial⟩⟩

theorem revised_structural_projection : ∃ e : α → Prop, P2double C e G := by
  exact ⟨fun _ => True, (p2double_iff_all C (fun _ => True) G).mpr (fun _ _ => trivial)⟩

-- The original premise is precisely the revised premise plus denotation.
theorem original_decomposition :
    P2 C E G ↔ Denotes C G ∧ P2double C E G := by
  constructor
  · intro p
    obtain ⟨x, d, he⟩ := (p2_iff_h C E G).mp p
    exact ⟨⟨x, d⟩, (strict_revised C E G d).mpr he⟩
  · intro h
    obtain ⟨⟨x, d⟩, p⟩ := h
    exact (strict_original C E G d).mpr ((strict_revised C E G d).mp p)

-- Projection of the complete reduced argument after eliminating g.
theorem named_conclusion_projection :
    (∃ g, UniqueMax C G g ∧ E g) ↔ P2 C E G :=
  (p2_iff_h C E G).symm

-- Exact one-coordinate variation; arbitrary existence facts about OTHER
-- objects are retained, not replaced by the all-true/all-false predicate.
def Eplus (E : α → Prop) (g : α) (x : α) : Prop := x = g ∨ E x
def Eminus (E : α → Prop) (g : α) (x : α) : Prop := x ≠ g ∧ E x

theorem off_target_preserved {g x : α} (h : x ≠ g) :
    (Eplus E g x ↔ E x) ∧ (Eminus E g x ↔ E x) := by
  constructor
  · constructor
    · intro he
      rcases he with eq | ex
      · exact False.elim (h eq)
      · exact ex
    · intro ex
      exact Or.inr ex
  · exact ⟨fun he => he.2, fun he => ⟨h, he⟩⟩

theorem local_flip {g : α} (d : UniqueMax C G g) :
    P2 C (Eplus E g) G ∧ ¬ P2 C (Eminus E g) G ∧
    P2double C (Eplus E g) G ∧ ¬ P2double C (Eminus E g) G := by
  have hp : Eplus E g g := Or.inl rfl
  have hn : ¬ Eminus E g g := fun h => h.1 rfl
  exact ⟨(strict_original C (Eplus E g) G d).mpr hp,
    fun h => hn ((strict_original C (Eminus E g) G d).mp h),
    (strict_revised C (Eplus E g) G d).mpr hp,
    fun h => hn ((strict_revised C (Eminus E g) G d).mp h)⟩

-- A sufficient condition for indeterminacy allowing E-dependent background:
-- it need only be invariant under changing E at the named object.
theorem invariant_background_indeterminate {g : α} (d : UniqueMax C G g)
    (J : (α → Prop) → Prop) (j : J E)
    (up : J E → J (Eplus E g)) (down : J E → J (Eminus E g)) :
    (∃ e, J e ∧ P2double C e G) ∧ (∃ e, J e ∧ ¬ P2double C e G) := by
  have flip := local_flip C E G d
  exact ⟨⟨Eplus E g, up j, flip.2.2.1⟩, ⟨Eminus E g, down j, flip.2.2.2⟩⟩

-- The same formal equivalence can hold with a distinct, independently
-- available premise. This is a logical observation, not a model of knowledge.
theorem zalta_chain (a b c : Prop) (ab : a ↔ b) (bc : b ↔ c) : a ↔ c :=
  ab.trans bc

#print axioms original_structural_projection
#print axioms revised_structural_projection
#print axioms original_decomposition
#print axioms named_conclusion_projection
#print axioms off_target_preserved
#print axioms local_flip
#print axioms invariant_background_indeterminate
#print axioms zalta_chain

-- V3: separate admissibility of a fresh constant from its use.
def P1 (C : α → Prop) (G : α → α → Prop) : Prop :=
  ∃ x, Maximal C G x

def AtMostOne (C : α → Prop) (G : α → α → Prop) : Prop :=
  ∀ x y, Maximal C G x → Maximal C G y → x = y

theorem denotes_iff_p1_atMostOne :
    Denotes C G ↔ P1 C G ∧ AtMostOne C G := by
  constructor
  · rintro ⟨g, dg⟩
    refine ⟨⟨g, dg.1⟩, ?_⟩
    intro x y hx hy
    exact (dg.2 x hx).trans (dg.2 y hy).symm
  · rintro ⟨⟨g, mg⟩, h⟩
    exact ⟨g, mg, fun y my => h y g my mg⟩

theorem admissible_iff_unique_expansion :
    Denotes C G ↔ ∃ g, UniqueMax C G g ∧
      ∀ h, UniqueMax C G h → h = g := by
  constructor
  · rintro ⟨g, dg⟩
    exact ⟨g, dg, fun h dh => dg.2 h dh.1⟩
  · rintro ⟨g, dg, _⟩
    exact ⟨g, dg⟩

theorem revised_admissibility (p : P1 C G) (k : Connected G) :
    Denotes C G := connected_unique C G k p

theorem revised_intermediate (p : P1 C G) (k : Connected G)
    (w : P2double C E G) : H C E G := by
  obtain ⟨g, dg⟩ := revised_admissibility C G p k
  exact ⟨g, dg, (strict_revised C E G dg).mp w⟩

theorem same_models_after_definition (g : α) :
    (UniqueMax C G g ∧ P2 C E G) ↔
    (UniqueMax C G g ∧ P2double C E G) := by
  constructor
  · rintro ⟨dg, p⟩
    exact ⟨dg, (strict_revised C E G dg).mpr ((strict_original C E G dg).mp p)⟩
  · rintro ⟨dg, w⟩
    exact ⟨dg, (strict_original C E G dg).mpr ((strict_revised C E G dg).mp w)⟩

-- With a fixed fresh-name-free proposition F, extension is conservative
-- whenever the denotation condition holds, independently of existence E.
theorem admissible_conservative (F : Prop) (u : Denotes C G) :
    (∀ g, UniqueMax C G g → F) ↔ F := by
  obtain ⟨g, dg⟩ := u
  exact ⟨fun h => h g dg, fun h _ _ => h⟩

-- No model-extensional predicate can distinguish equal propositions.
-- This concerns semantic classifiers only, not syntax or epistemology.
theorem extensional_classifier_limit (g : α) (f : Prop → Prop) :
    f (UniqueMax C G g ∧ P2 C E G) ↔
    f (UniqueMax C G g ∧ P2double C E G) := by
  have eq := propext (same_models_after_definition C E G g)
  rw [eq]

#print axioms denotes_iff_p1_atMostOne
#print axioms admissible_iff_unique_expansion
#print axioms revised_admissibility
#print axioms revised_intermediate
#print axioms same_models_after_definition
#print axioms admissible_conservative
#print axioms extensional_classifier_limit
end ZaltaAudit