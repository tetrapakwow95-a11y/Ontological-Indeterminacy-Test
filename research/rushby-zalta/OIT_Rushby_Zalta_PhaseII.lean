import Lean

/-!
OIT / Rushby–Oppenheimer–Zalta, phase II. Candidate; not compiled here.
Sources: Oppenheimer & Zalta, On Anselm's Ontological Argument in
Proslogion II, §§2–3, preprint pp. 4–10; Rushby, updated May 2022,
§§2,7. This is a classical FOL relational reconstruction on the domain
where the definite description denotes uniquely, NOT a formalization
of their full free logic or a historical judgment about entitlement.
The external evidence policy is OIT's proposed abstraction.
-/
namespace OIT.RushbyZaltaPhaseII

universe u
abbrev Formula (X : Type u) := X → Prop

def Entails {X : Type u} (p q : Formula X) : Prop := ∀ x, p x → q x

def Ind {X : Type u} (p q : Formula X) : Prop :=
  (∃ x, p x ∧ q x) ∧ (∃ x, p x ∧ ¬ q x)

def Strict {X : Type u} (p q c : Formula X) : Prop :=
  ∀ x, p x → (q x ↔ c x)

-- Evidence can be any model restriction. Strict equivalence survives it.
theorem evidence_equivalence {X : Type u} (p q c e : Formula X)
    (h : Strict p q c) :
    (Entails (fun x => p x ∧ e x) q ↔
     Entails (fun x => p x ∧ e x) c) := by
  constructor
  · intro hq x hx
    exact (h x hx.1).mp (hq x hx)
  · intro hc x hx
    exact (h x hx.1).mpr (hc x hx)

-- Strict begging cannot by itself distinguish evidence for the premise
-- from evidence for the conclusion on the same background.
theorem same_models {X : Type u} (p q c : Formula X)
    (h : Strict p q c) :
    ∀ x, (p x ∧ q x) ↔ (p x ∧ c x) := by
  intro x
  exact ⟨fun hx => ⟨hx.1, (h x hx.1).mp hx.2⟩,
    fun hx => ⟨hx.1, (h x hx.1).mpr hx.2⟩⟩

theorem ind_transfer {X : Type u} (p q c : Formula X)
    (h : Strict p q c) : Ind p q ↔ Ind p c := by
  constructor
  · rintro ⟨⟨x, hp, hq⟩, ⟨y, hp', hnq⟩⟩
    exact ⟨⟨x, hp, (h x hp).mp hq⟩,
      ⟨y, hp', fun hc => hnq ((h y hp').mpr hc)⟩⟩
  · rintro ⟨⟨x, hp, hc⟩, ⟨y, hp', hnc⟩⟩
    exact ⟨⟨x, hp, (h x hp).mpr hc⟩,
      ⟨y, hp', fun hq => hnc ((h y hp').mp hq)⟩⟩

structure Model where
  D : Type
  g : D
  conceivable : D → Prop
  greater : D → D → Prop
  real : D → Prop
  evidence : Prop

def Maximal (m : Model) (x : m.D) : Prop :=
  m.conceivable x ∧ ¬ ∃ y, m.greater y x ∧ m.conceivable y

def Connected (m : Model) : Prop :=
  ∀ x y : m.D, m.greater x y ∨ m.greater y x ∨ x = y

-- g names the uniquely denoting description on this restricted class.
def Base (m : Model) : Prop := Maximal m m.g ∧ Connected m

def Premise2 (m : Model) : Prop :=
  ¬ m.real m.g → ∃ y, m.greater y m.g ∧ m.conceivable y

def Goal (m : Model) : Prop := m.real m.g

def ExistentialGoal (m : Model) : Prop :=
  ∃ x, Maximal m x ∧ m.real x

theorem unique_maximal (m : Model) (h : Base m) :
    ∀ x, Maximal m x → x = m.g := by
  intro x hx
  rcases h.2 x m.g with hgt | hgt | heq
  · exact False.elim (h.1.2 ⟨x, hgt, hx.1⟩)
  · exact False.elim (hx.2 ⟨m.g, hgt, h.1.1⟩)
  · exact heq

theorem premise_one (m : Model) (h : Base m) : ∃ x, Maximal m x :=
  ⟨m.g, h.1⟩

theorem existential_goal_exact (m : Model) (h : Base m) :
    ExistentialGoal m ↔ Goal m := by
  constructor
  · rintro ⟨x, hx, hr⟩
    have heq := unique_maximal m h x hx
    rw [heq] at hr
    exact hr
  · intro hr
    exact ⟨m.g, h.1, hr⟩

-- Rushby's strict flag on the restricted original Premise 2.
theorem original_strict : Strict Base Premise2 Goal := by
  intro m hb
  constructor
  · intro hp
    change m.real m.g
    by_cases hr : m.real m.g
    · exact hr
    · exact False.elim (hb.1.2 (hp hr))
  · intro hr hn
    exact False.elim (hn hr)

theorem original_valid : Entails (fun m => Base m ∧ Premise2 m) Goal := by
  intro m h
  exact (original_strict m h.1).mp h.2

-- Same conceivability and greatness; actual-existence predicate varies.
def toy (r e : Prop) : Model :=
  ⟨Unit, (), fun _ => True, fun _ _ => False, fun _ => r, e⟩

theorem toy_base (r e : Prop) : Base (toy r e) := by
  constructor
  · exact ⟨True.intro, fun h => by
      rcases h with ⟨y, hy, _⟩
      exact hy⟩
  · intro x y
    cases x
    cases y
    exact Or.inr (Or.inr rfl)

theorem original_indeterminate : Ind Base Goal := by
  exact ⟨⟨toy True False, toy_base True False, True.intro⟩,
    ⟨toy False False, toy_base False False, fun h => h⟩⟩

theorem premise2_indeterminate : Ind Base Premise2 :=
  (ind_transfer Base Premise2 Goal original_strict).mpr original_indeterminate

-- OUR evidence policy: an independently licensed external evidence
-- atom and an explicit bridge to P2, rather than assuming Goal directly.
def Evidence (s g : Bool) (m : Model) : Prop :=
  Base m ∧ (m.evidence → Premise2 m) ∧
  (s = true → m.evidence) ∧ (g = true → Goal m)

theorem evidence_consistent (s g : Bool) : ∃ m, Evidence s g m := by
  have hb := toy_base True True
  have hp : Premise2 (toy True True) :=
    (original_strict (toy True True) hb).mpr True.intro
  exact ⟨toy True True, hb, fun _ => hp, fun _ => True.intro,
    fun _ => True.intro⟩

theorem support_exact (s g : Bool) :
    Entails (Evidence s g) Premise2 ↔ s = true ∨ g = true := by
  constructor
  · intro h
    cases s with
    | true => exact Or.inl rfl
    | false =>
      cases g with
      | true => exact Or.inr rfl
      | false =>
        have hb := toy_base False False
        have he : Evidence false false (toy False False) := by
          refine ⟨hb, ?_, ?_, ?_⟩
          · intro hf
            exact False.elim hf
          · intro hf
            cases hf
          · intro hf
            cases hf
        have hg := (original_strict (toy False False) hb).mp (h _ he)
        exact False.elim hg
  · intro hs m hm
    rcases hs with hs | hg
    · exact hm.2.1 (hm.2.2.1 hs)
    · exact (original_strict m hm.1).mpr (hm.2.2.2 hg)

theorem goal_support_exact (s g : Bool) :
    Entails (Evidence s g) Goal ↔ s = true ∨ g = true := by
  constructor
  · intro h
    apply (support_exact s g).mp
    intro m hm
    exact (original_strict m hm.1).mpr (h m hm)
  · intro h m hm
    exact (original_strict m hm.1).mp ((support_exact s g).mpr h m hm)

def Licensed (s : Bool) : Prop := Entails (Evidence s false) Premise2

theorem license_exact (s : Bool) : Licensed s ↔ s = true := by
  change Entails (Evidence s false) Premise2 ↔ s = true
  rw [support_exact]
  simp

-- Same object-language argument, two different evidence contexts.
-- This is NOT a theorem that the historical premise is actually licensed.
theorem context_split : Strict Base Premise2 Goal ∧
    Licensed true ∧ ¬ Licensed false := by
  refine ⟨original_strict, (license_exact true).mpr rfl, ?_⟩
  intro h
  have hf := (license_exact false).mp h
  cases hf

#print axioms evidence_equivalence
#print axioms same_models
#print axioms ind_transfer
#print axioms unique_maximal
#print axioms premise_one
#print axioms existential_goal_exact
#print axioms original_strict
#print axioms original_valid
#print axioms toy_base
#print axioms original_indeterminate
#print axioms premise2_indeterminate
#print axioms evidence_consistent
#print axioms support_exact
#print axioms goal_support_exact
#print axioms license_exact
#print axioms context_split

end OIT.RushbyZaltaPhaseII