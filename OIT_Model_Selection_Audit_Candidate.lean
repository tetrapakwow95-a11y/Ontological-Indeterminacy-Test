import Mathlib

/-!
OIT — Symmetry-Constrained Model Selection Audit.
A family of permitted symmetries is represented by an explicit relation.
No assertion is made that a particular philosophical evidence base fixes
this family. Neutrality is a conditional constraint, not an epistemic
axiom. Claims and interpretation classes are metatheoretic predicates.
-/
namespace OIT.ModelSelectionAudit

abbrev Claim (W : Type) := W → Prop
abbrev Rel (W : Type) := W → W → Prop

def Entails {W : Type} (g q : Claim W) : Prop :=
  ∀ w, g w → q w

def Live {W : Type} (g : Claim W) : Prop := ∃ w, g w

def Refines {W : Type} (g s : Claim W) : Prop :=
  ∀ w, s w → g w

def Neutral {W : Type} (r : Rel W) (s : Claim W) : Prop :=
  ∀ x y, r x y → s x → s y

def Orbit {W : Type} (r : Rel W) (x : W) : Claim W :=
  fun y => r x y

def Pure {W : Type} (r : Rel W) (g q : Claim W) (x : W) : Prop :=
  ∀ y, r x y → g y ∧ q y

def Admissible {W : Type} (r : Rel W) (g q s : Claim W) : Prop :=
  Live s ∧ Refines g s ∧ Neutral r s ∧ Entails s q

def Mixed {W : Type} (r : Rel W) (q : Claim W) (x : W) : Prop :=
  (∃ y, r x y ∧ q y) ∧ (∃ y, r x y ∧ ¬ q y)

theorem neutral_contains_orbit {W : Type} (r : Rel W)
    (s : Claim W) (x : W) (hn : Neutral r s) (hx : s x) :
    ∀ y, Orbit r x y → s y :=
  fun y hy => hn x y hy hx

theorem orbit_neutral {W : Type} (r : Rel W)
    (ht : ∀ x y z, r x y → r y z → r x z) (x : W) :
    Neutral r (Orbit r x) :=
  fun _ _ hy hx => ht x _ _ hx hy

theorem orbit_live {W : Type} (r : Rel W)
    (hr : ∀ x, r x x) (x : W) : Live (Orbit r x) :=
  ⟨x, hr x⟩

theorem selected_implies_pure {W : Type} (r : Rel W)
    (g q s : Claim W) (ha : Admissible r g q s)
    (x : W) (hx : s x) : Pure r g q x :=
  fun y hy => ⟨ha.2.1 y (ha.2.2.1 x y hy hx),
    ha.2.2.2 y (ha.2.2.1 x y hy hx)⟩

theorem pure_orbit_admissible {W : Type} (r : Rel W)
    (g q : Claim W) (hr : ∀ x, r x x)
    (ht : ∀ x y z, r x y → r y z → r x z)
    (x : W) (hp : Pure r g q x) :
    Admissible r g q (Orbit r x) :=
  ⟨orbit_live r hr x, fun y hy => (hp y hy).1,
    orbit_neutral r ht x, fun y hy => (hp y hy).2⟩

theorem exact_neutral_selection {W : Type} (r : Rel W)
    (g q : Claim W) (hr : ∀ x, r x x)
    (ht : ∀ x y z, r x y → r y z → r x z) :
    (∃ s : Claim W, Admissible r g q s) ↔
      ∃ x, Pure r g q x := by
  constructor
  · rintro ⟨s,ha⟩
    obtain ⟨x,hx⟩ := ha.1
    exact ⟨x,selected_implies_pure r g q s ha x hx⟩
  · rintro ⟨x,hx⟩
    exact ⟨Orbit r x,pure_orbit_admissible r g q hr ht x hx⟩

theorem mixed_blocks_selection {W : Type} (r : Rel W)
    (g q s : Claim W) (ha : Admissible r g q s)
    (x : W) (hm : Mixed r q x) : ¬ s x := by
  intro hx
  obtain ⟨y,hy,hn⟩ := hm.2
  exact hn (selected_implies_pure r g q s ha x hx y hy).2

theorem all_mixed_no_selection {W : Type} (r : Rel W)
    (g q : Claim W) (hm : ∀ x, g x → Mixed r q x) :
    ¬ ∃ s : Claim W, Admissible r g q s := by
  rintro ⟨s,ha⟩
  obtain ⟨x,hx⟩ := ha.1
  exact mixed_blocks_selection r g q s ha x (hm x (ha.2.1 x hx)) hx

theorem maximal_pure_neutral {W : Type} (r : Rel W)
    (g q : Claim W)
    (ht : ∀ x y z, r x y → r y z → r x z) :
    Neutral r (Pure r g q) :=
  fun x y hxy hx z hyz => hx z (ht x y z hxy hyz)

theorem maximal_pure_refines {W : Type} (r : Rel W)
    (g q : Claim W) (hr : ∀ x, r x x) :
    Refines g (Pure r g q) :=
  fun x hx => (hx x (hr x)).1

theorem maximal_pure_entails {W : Type} (r : Rel W)
    (g q : Claim W) (hr : ∀ x, r x x) :
    Entails (Pure r g q) q :=
  fun x hx => (hx x (hr x)).2

theorem maximal_pure_contains_every_selection {W : Type} (r : Rel W)
    (g q s : Claim W) (ha : Admissible r g q s) :
    Refines (Pure r g q) s :=
  fun x hx => selected_implies_pure r g q s ha x hx

theorem maximal_pure_admissible {W : Type} (r : Rel W)
    (g q : Claim W) (hr : ∀ x, r x x)
    (ht : ∀ x y z, r x y → r y z → r x z)
    (hl : Live (Pure r g q)) :
    Admissible r g q (Pure r g q) :=
  ⟨hl,maximal_pure_refines r g q hr,
    maximal_pure_neutral r g q ht,maximal_pure_entails r g q hr⟩

theorem target_itself_neutral_if_stable {W : Type} (r : Rel W)
    (q : Claim W) (hs : ∀ x y, r x y → (q x ↔ q y)) :
    Neutral r q :=
  fun x y h hx => (hs x y h).mp hx

theorem joint_neutral {W : Type} (r : Rel W)
    (g q : Claim W) (hg : Neutral r g) (hq : Neutral r q) :
    Neutral r (fun w => g w ∧ q w) :=
  fun x y h hx => ⟨hg x y h hx.1,hq x y h hx.2⟩

theorem stable_target_allows_selection {W : Type} (r : Rel W)
    (g q : Claim W) (hg : Neutral r g)
    (hq : Neutral r q) (hl : Live (fun w => g w ∧ q w)) :
    Admissible r g q (fun w => g w ∧ q w) :=
  ⟨hl,fun _ h => h.1,joint_neutral r g q hg hq,fun _ h => h.2⟩

theorem more_symmetries_reduce_options {W : Type} (r t : Rel W)
    (g q s : Claim W) (h : ∀ x y, r x y → t x y)
    (ha : Admissible t g q s) : Admissible r g q s :=
  ⟨ha.1,ha.2.1,fun x y hxy hx => ha.2.2.1 x y (h x y hxy) hx,ha.2.2.2⟩

-- A maximally symmetric two-world base forbids any live neutral
-- selection that settles the target.
def All (_ : Bool) : Prop := True
def Target (x : Bool) : Prop := x = true
def Universal (_ _ : Bool) : Prop := True

theorem universal_mixed (x : Bool) : Mixed Universal Target x :=
  ⟨⟨true,True.intro,rfl⟩,
    ⟨false,True.intro,by change (false : Bool) ≠ true; decide⟩⟩

theorem universal_no_selection :
    ¬ ∃ s : Claim Bool, Admissible Universal All Target s :=
  all_mixed_no_selection Universal All Target (fun x _ => universal_mixed x)

-- Neutrality relative to the identity relation is too weak to prohibit
-- an unsupported selection.
def Identity (x y : Bool) : Prop := x = y

theorem identity_neutral (s : Claim Bool) : Neutral Identity s := by
  intro x y h hx
  change x = y at h
  exact h ▸ hx

theorem identity_allows_selection :
    Admissible Identity All Target Target :=
  ⟨⟨true,rfl⟩,fun _ _ => True.intro,identity_neutral Target,fun _ h => h⟩

theorem original_target_not_entailed : ¬ Entails All Target := by
  intro h
  have hf := h false True.intro
  change false = true at hf
  cases hf

theorem neutral_not_justified :
    Admissible Identity All Target Target ∧ ¬ Entails All Target :=
  ⟨identity_allows_selection,original_target_not_entailed⟩

-- Even a nontrivial family of symmetries can leave a pure orbit.
abbrev World := Bool × Bool
def SameFirst (x y : World) : Prop := x.1 = y.1
def G (_ : World) : Prop := True
def Q (x : World) : Prop := x.1 = true

theorem first_neutral : Neutral SameFirst Q := by
  intro x y h hx
  change x.1 = y.1 at h
  change x.1 = true at hx
  change y.1 = true
  exact h.symm.trans hx

theorem nontrivial_neutral_selection : Admissible SameFirst G Q Q :=
  ⟨⟨(true,false),rfl⟩,fun _ _ => True.intro,first_neutral,fun _ h => h⟩

theorem nontrivial_symmetry_exists :
    ∃ x y : World, SameFirst x y ∧ x ≠ y := by
  refine ⟨(true,false),(true,true),rfl,?_⟩
  intro h
  have hf := congrArg Prod.snd h
  change false = true at hf
  cases hf

theorem nontrivial_base_open :
    (∃ x, G x ∧ Q x) ∧ (∃ x, G x ∧ ¬ Q x) :=
  ⟨⟨(true,false),True.intro,rfl⟩,
    ⟨(false,false),True.intro,by change (false : Bool) ≠ true; decide⟩⟩

end OIT.ModelSelectionAudit

#print axioms OIT.ModelSelectionAudit.neutral_contains_orbit
#print axioms OIT.ModelSelectionAudit.orbit_neutral
#print axioms OIT.ModelSelectionAudit.orbit_live
#print axioms OIT.ModelSelectionAudit.selected_implies_pure
#print axioms OIT.ModelSelectionAudit.pure_orbit_admissible
#print axioms OIT.ModelSelectionAudit.exact_neutral_selection
#print axioms OIT.ModelSelectionAudit.mixed_blocks_selection
#print axioms OIT.ModelSelectionAudit.all_mixed_no_selection
#print axioms OIT.ModelSelectionAudit.maximal_pure_neutral
#print axioms OIT.ModelSelectionAudit.maximal_pure_refines
#print axioms OIT.ModelSelectionAudit.maximal_pure_entails
#print axioms OIT.ModelSelectionAudit.maximal_pure_contains_every_selection
#print axioms OIT.ModelSelectionAudit.maximal_pure_admissible
#print axioms OIT.ModelSelectionAudit.target_itself_neutral_if_stable
#print axioms OIT.ModelSelectionAudit.joint_neutral
#print axioms OIT.ModelSelectionAudit.stable_target_allows_selection
#print axioms OIT.ModelSelectionAudit.more_symmetries_reduce_options
#print axioms OIT.ModelSelectionAudit.universal_mixed
#print axioms OIT.ModelSelectionAudit.universal_no_selection
#print axioms OIT.ModelSelectionAudit.identity_neutral
#print axioms OIT.ModelSelectionAudit.identity_allows_selection
#print axioms OIT.ModelSelectionAudit.original_target_not_entailed
#print axioms OIT.ModelSelectionAudit.neutral_not_justified
#print axioms OIT.ModelSelectionAudit.first_neutral
#print axioms OIT.ModelSelectionAudit.nontrivial_neutral_selection
#print axioms OIT.ModelSelectionAudit.nontrivial_symmetry_exists
#print axioms OIT.ModelSelectionAudit.nontrivial_base_open
#eval Lean.versionString
