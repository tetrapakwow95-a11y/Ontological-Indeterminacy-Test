import Mathlib

/-! VI-6C: first-order predicate-level reconstruction of contingency.
Frozen original OIT core and selected VerticalThirdWayCompanion declarations
from OIT_Final_Cohoe_Companion_Candidate.lean, blob 5059852b07c732facbef2fd70445aba308dc4cef. No modal necessity, no claim of literal historical transcription.
Common means one independent necessary source of every contingent object,
not an explanation of a totality treated as a further object. -/
namespace OIT

structure Model where
  D : Type
  R : D → D → Prop
  sphere : D → Prop
  marker : D → Prop

def Derived (m : Model) (v : m.D) : Prop := ∃ u, m.R u v

def Skeleton (m : Model) : Prop :=
  (∀ v, ¬ m.R v v) ∧
  (∀ u v w, m.R u v → m.R v w → m.R u w) ∧
  (∀ u v, m.R u v → m.sphere u ∧ m.sphere v) ∧
  (∃ v, m.sphere v)

def Basis (m : Model) : Prop :=
  Skeleton m ∧ (∃ v, m.marker v) ∧
  (∀ v, m.marker v → Derived m v)

def Omega (m : Model) : Prop :=
  ∃ v, m.sphere v ∧ ¬ Derived m v

def Phi (m : Model) : Prop :=
  ∃ v, m.sphere v ∧ ¬ m.marker v

def BridgeOmega (m : Model) : Prop :=
  ∀ v, m.sphere v → ∃ z, m.sphere z ∧ ¬ Derived m z ∧
    (z = v ∨ m.R z v)

def BridgeP (m : Model) : Prop :=
  ∀ v, m.marker v → ∃ z, ¬ m.marker z ∧ m.R z v

def Entails (G target : Model → Prop) : Prop :=
  ∀ m, G m → target m

def Indeterminate (G target : Model → Prop) : Prop :=
  ¬ Entails G target ∧ ¬ Entails G (fun m => ¬ target m)

-- Canonical model N: an infinite regress.
def regress : Model where
  D := Nat
  R := fun u v => v < u
  sphere := fun _ => True
  marker := fun _ => True

-- Canonical model P: false is the source, true the derived member.
def pair : Model where
  D := Bool
  R := fun u v => u = false ∧ v = true
  sphere := fun _ => True
  marker := fun v => v = true

theorem regress_basis : Basis regress := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v
    exact Nat.lt_irrefl v
  · intro u v w huv hvw
    exact Nat.lt_trans hvw huv
  · intro u v h
    exact ⟨True.intro, True.intro⟩
  · exact ⟨Nat.zero, True.intro⟩
  · exact ⟨Nat.zero, True.intro⟩
  · intro v h
    exact ⟨Nat.succ v, Nat.lt_succ_self v⟩

theorem regress_no_omega : ¬ Omega regress := by
  rintro ⟨v, hs, hn⟩
  exact hn ⟨Nat.succ v, Nat.lt_succ_self v⟩

theorem regress_no_phi : ¬ Phi regress := by
  rintro ⟨v, hs, hn⟩
  exact hn True.intro

theorem pair_basis : Basis pair := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v
    cases v <;> simp [pair]
  · intro u v w
    cases u <;> cases v <;> cases w <;> simp [pair]
  · intro u v h
    exact ⟨True.intro, True.intro⟩
  · exact ⟨false, True.intro⟩
  · exact ⟨true, rfl⟩
  · intro v h
    exact ⟨false, rfl, h⟩

theorem pair_omega : Omega pair := by
  refine ⟨false, True.intro, ?_⟩
  simp [Derived, pair]

theorem pair_phi : Phi pair := by
  refine ⟨false, True.intro, ?_⟩
  simp [pair]

-- Two-model principle, used by Lemma 1 and the transfer proposition.
theorem two_models (G target : Model → Prop)
    (n p : Model) (hn : G n) (hp : G p)
    (neg : ¬ target n) (pos : target p) : Indeterminate G target := by
  constructor
  · intro h
    exact neg (h n hn)
  · intro h
    exact h p hp pos

theorem lemma1_omega : Indeterminate Basis Omega :=
  two_models Basis Omega regress pair regress_basis pair_basis
    regress_no_omega pair_omega

theorem lemma1_phi : Indeterminate Basis Phi :=
  two_models Basis Phi regress pair regress_basis pair_basis
    regress_no_phi pair_phi

-- Selected rungs of Lemma 2.
theorem bridge_omega_implies_omega (m : Model)
    (hs : Skeleton m) (hb : BridgeOmega m) : Omega m := by
  obtain ⟨v, hv⟩ := hs.2.2.2
  obtain ⟨z, hz, hnd, hrel⟩ := hb v hv
  exact ⟨z, hz, hnd⟩

theorem omega_implies_phi (m : Model)
    (h : Basis m) (ho : Omega m) : Phi m := by
  obtain ⟨v, hv, hn⟩ := ho
  exact ⟨v, hv, fun hm => hn (h.2.2 v hm)⟩

theorem bridge_omega_implies_bridge_p (m : Model)
    (h : Basis m) (hb : BridgeOmega m) : BridgeP m := by
  intro v hv
  have hd : Derived m v := h.2.2 v hv
  have hsp : m.sphere v := by
    obtain ⟨u, hu⟩ := hd
    exact (h.1.2.2.1 u v hu).2
  obtain ⟨z, hz, hnd, hrel⟩ := hb v hsp
  have hnm : ¬ m.marker z := fun hm => hnd (h.2.2 z hm)
  refine ⟨z, hnm, ?_⟩
  rcases hrel with heq | hr
  · subst z
    exact (hnd hd).elim
  · exact hr

theorem bridge_p_implies_phi (m : Model)
    (h : Basis m) (hb : BridgeP m) : Phi m := by
  obtain ⟨v, hv⟩ := h.2.1
  obtain ⟨z, hn, hr⟩ := hb v hv
  exact ⟨z, (h.1.2.2.1 z v hr).1, hn⟩

-- Regression test for the erroneous sentence in manuscript section 4.5.
-- Delta := Phi is true in pair and false in regress, but another regress
-- model satisfies Delta and still has no first source.
def markedRegress : Model where
  D := Nat
  R := fun u v => v < u
  sphere := fun _ => True
  marker := fun v => v = 0

theorem marked_regress_basis : Basis markedRegress := by
  refine ⟨regress_basis.1, ?_, ?_⟩
  · exact ⟨Nat.zero, rfl⟩
  · intro v h
    exact ⟨Nat.succ v, Nat.lt_succ_self v⟩

theorem marked_regress_phi : Phi markedRegress := by
  refine ⟨Nat.succ Nat.zero, True.intro, ?_⟩
  exact Nat.succ_ne_zero Nat.zero

theorem marked_regress_no_omega : ¬ Omega markedRegress :=
  regress_no_omega

theorem section45_counterexample :
    Phi pair ∧ ¬ Phi regress ∧
    Indeterminate (fun m => Basis m ∧ Phi m) Omega := by
  refine ⟨pair_phi, regress_no_phi, ?_⟩
  exact two_models (fun m => Basis m ∧ Phi m) Omega
    markedRegress pair ⟨marked_regress_basis, marked_regress_phi⟩
    ⟨pair_basis, pair_phi⟩ marked_regress_no_omega pair_omega

-- Corrected semantic criterion (classical logic).
theorem corrected_criterion (G delta target : Model → Prop) :
    Entails (fun m => G m ∧ delta m) target ↔
    ¬ ∃ m, G m ∧ delta m ∧ ¬ target m := by
  classical
  constructor
  · intro h hex
    obtain ⟨m, hg, hd, hn⟩ := hex
    exact hn (h m ⟨hg, hd⟩)
  · intro h m hm
    apply Classical.byContradiction
    intro hn
    exact h ⟨m, hm.1, hm.2, hn⟩


end OIT
namespace OIT.VerticalThirdWayCompanion

def LocalBase (m : Model) (C N : m.D → Prop) : Prop :=
  Basis m ∧ (∀ x, m.sphere x) ∧ (∃ x, C x) ∧
    (∀ x, C x ↔ ¬ N x) ∧ (∀ x, C x → Derived m x)

def NecessaryExists (m : Model) (N : m.D → Prop) : Prop := ∃ x, N x

def IndependentNecessary (m : Model) (N : m.D → Prop) : Prop :=
  ∃ x, N x ∧ ¬ Derived m x

def CommonPairGround (m : Model) : Prop :=
  ∀ x y, ∃ z, m.R z x ∧ m.R z y

def GlobalSource (m : Model) : Prop :=
  ∃ z, ∀ x, x ≠ z → m.R z x

def NecessaryWF (m : Model) (N : m.D → Prop) : Prop :=
  WellFounded (fun x y : m.D => N x ∧ N y ∧ m.R x y)

def NecessaryClosure (m : Model) (N : m.D → Prop) : Prop :=
  ∀ x, N x → Derived m x → ∃ y, N y ∧ m.R y x

theorem root_is_necessary (m : Model) (C N : m.D → Prop)
    (h : LocalBase m C N) (x : m.D) (hx : ¬ Derived m x) : N x := by
  classical
  by_contra hn
  exact hx (h.2.2.2.2 x ((h.2.2.2.1 x).mpr hn))

def allContingent : regress.D → Prop := fun _ => True
def noNecessary : regress.D → Prop := fun _ => False

theorem regress_every_derived (x : regress.D) : Derived regress x := by
  exact ⟨Nat.succ x, Nat.lt_succ_self x⟩

theorem all_contingent_base : LocalBase regress allContingent noNecessary := by
  refine ⟨regress_basis, ?_, ?_, ?_, ?_⟩
  · intro x; trivial
  · exact ⟨Nat.zero, True.intro⟩
  · intro x; simp [allContingent, noNecessary]
  · intro x hx; exact regress_every_derived x

def mixedN : regress.D → Prop := fun x => x = Nat.zero
def mixedC : regress.D → Prop := fun x => x ≠ Nat.zero

theorem mixed_base : LocalBase regress mixedC mixedN := by
  refine ⟨regress_basis, ?_, ?_, ?_, ?_⟩
  · intro x; trivial
  · exact ⟨(1 : Nat), by change (1 : Nat) ≠ 0; omega⟩
  · intro x; rfl
  · intro x hx; exact regress_every_derived x

theorem mixed_has_necessary : NecessaryExists regress mixedN := by
  exact ⟨Nat.zero, rfl⟩

def pairC : pair.D → Prop := fun x => x = true
def pairN : pair.D → Prop := fun x => x = false

theorem positive_base : LocalBase pair pairC pairN := by
  refine ⟨pair_basis, ?_, ?_, ?_, ?_⟩
  · intro x; trivial
  · exact ⟨true, rfl⟩
  · intro x
    cases x <;> simp [pairC, pairN] <;> rfl
  · intro x hx
    exact ⟨false, rfl, hx⟩

theorem positive_target : IndependentNecessary pair pairN := by
  refine ⟨false, rfl, ?_⟩
  rintro ⟨y, hy⟩
  change y = false ∧ false = true at hy
  cases hy.2


end OIT.VerticalThirdWayCompanion

namespace OIT.ContingencyTargetAudit
open VerticalThirdWayCompanion

def J (m : Model) (N : m.D → Prop) (x : m.D) : Prop :=
  N x ∧ ¬ Derived m x

def Distributed (m : Model) (C N : m.D → Prop) : Prop :=
  ∀ x, C x → ∃ y, J m N y ∧ m.R y x

def Common (m : Model) (C N : m.D → Prop) : Prop :=
  ∃ y, J m N y ∧ ∀ x, C x → m.R y x

def UniqueIndependent (m : Model) (N : m.D → Prop) : Prop :=
  ∀ x y, J m N x → J m N y → x = y

def UniformCoverage (m : Model) (C N : m.D → Prop) : Prop :=
  ∀ y, J m N y → ∀ x, C x → m.R y x

theorem common_distributed (m : Model) (C N : m.D → Prop) :
    Common m C N → Distributed m C N := by
  rintro ⟨y, hy, h⟩ x hx
  exact ⟨y, hy, h x hx⟩

theorem distributed_independent (m : Model) (C N : m.D → Prop)
    (h : LocalBase m C N) :
    Distributed m C N → IndependentNecessary m N := by
  intro hd
  obtain ⟨x, hx⟩ := h.2.2.1
  obtain ⟨y, hy, _⟩ := hd x hx
  exact ⟨y, hy⟩

theorem independent_necessary (m : Model) (N : m.D → Prop) :
    IndependentNecessary m N → NecessaryExists m N := by
  rintro ⟨x, hx, _⟩
  exact ⟨x, hx⟩

theorem independence_root_exact (m : Model) (C N : m.D → Prop)
    (h : LocalBase m C N) :
    IndependentNecessary m N ↔ Omega m := by
  constructor
  · rintro ⟨x, _, hx⟩
    exact ⟨x, h.2.1 x, hx⟩
  · rintro ⟨x, _, hx⟩
    exact ⟨x, root_is_necessary m C N h x hx, hx⟩

theorem distributed_on_unique (m : Model) (C N : m.D → Prop)
    (h : LocalBase m C N) (hu : UniqueIndependent m N) :
    Distributed m C N ↔ Common m C N := by
  constructor
  · intro hd
    obtain ⟨y, hy⟩ := distributed_independent m C N h hd
    refine ⟨y, hy, ?_⟩
    intro x hx
    obtain ⟨z, hz, hr⟩ := hd x hx
    have he := hu z y hz hy
    subst z
    exact hr
  · exact common_distributed m C N

theorem distributed_on_uniform (m : Model) (C N : m.D → Prop)
    (h : LocalBase m C N) (hu : UniformCoverage m C N) :
    Distributed m C N ↔ Common m C N := by
  constructor
  · intro hd
    obtain ⟨y, hy⟩ := distributed_independent m C N h hd
    exact ⟨y, hy, hu y hy⟩
  · exact common_distributed m C N

theorem independent_on_uniform (m : Model) (C N : m.D → Prop)
    (hu : UniformCoverage m C N) :
    IndependentNecessary m N ↔ Common m C N := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, hy, hu y hy⟩
  · rintro ⟨y, hy, _⟩
    exact ⟨y, hy⟩

theorem uniform_on_unique (m : Model) (C N : m.D → Prop)
    (hu : UniqueIndependent m N) :
    Common m C N → UniformCoverage m C N := by
  rintro ⟨y, hy, hc⟩ z hz
  have he := hu z y hz hy
  subst z
  exact hc

-- Same domain, necessity/contingency and independent sources.
-- Only coverage changes: separate fibers versus shared coverage.
abbrev D4 := Bool × Bool
abbrev grid (shared : Bool) : Model where
  D := D4
  R := fun x y => x.1 = false ∧ y.1 = true ∧
    (shared = true ∨ x.2 = y.2)
  sphere := fun _ => True
  marker := fun x => x.1 = true

def gridC (x : D4) : Prop := x.1 = true
def gridN (x : D4) : Prop := x.1 = false

theorem grid_base (s : Bool) : LocalBase (grid s) gridC gridN := by
  have hb : Basis (grid s) := by
    refine ⟨⟨?_, ?_, ?_, ⟨(false,false), trivial⟩⟩,
      ⟨(true,false), rfl⟩, ?_⟩
    · intro x hx
      exact Bool.noConfusion (hx.1.symm.trans hx.2.1)
    · intro x y z hxy hyz
      exact False.elim (Bool.noConfusion (hyz.1.symm.trans hxy.2.1))
    · intro x y _
      exact ⟨trivial, trivial⟩
    · intro x hx
      exact ⟨(false,x.2), rfl, hx, Or.inr rfl⟩
  refine ⟨hb, fun _ => trivial, ⟨(true,false), rfl⟩, ?_, ?_⟩
  · intro x
    cases h : x.1 <;> simp [gridC, gridN, h]
  · intro x hx
    exact ⟨(false,x.2), rfl, hx, Or.inr rfl⟩

theorem grid_j_exact (s : Bool) (x : D4) :
    J (grid s) gridN x ↔ gridN x := by
  constructor
  · exact fun h => h.1
  · intro hx
    refine ⟨hx, ?_⟩
    rintro ⟨y, hy⟩
    exact Bool.noConfusion (hx.symm.trans hy.2.1)

theorem grid_distributed (s : Bool) : Distributed (grid s) gridC gridN := by
  intro x hx
  exact ⟨(false,x.2), (grid_j_exact s _).mpr rfl,
    rfl, hx, Or.inr rfl⟩

theorem split_not_common : ¬ Common (grid false) gridC gridN := by
  rintro ⟨y, _, h⟩
  have h0 := (h (true,false) rfl).2.2
  have h1 := (h (true,true) rfl).2.2
  have e0 : y.2 = false := h0.resolve_left (by decide)
  have e1 : y.2 = true := h1.resolve_left (by decide)
  exact Bool.noConfusion (e0.symm.trans e1)

theorem shared_uniform : UniformCoverage (grid true) gridC gridN := by
  intro y hy x hx
  exact ⟨hy.1, hx, Or.inl rfl⟩

theorem shared_common : Common (grid true) gridC gridN :=
  (distributed_on_uniform _ _ _ (grid_base true) shared_uniform).mp
    (grid_distributed true)

theorem grid_not_unique (s : Bool) : ¬ UniqueIndependent (grid s) gridN := by
  intro hu
  have he := hu (false,false) (false,true)
    ((grid_j_exact s _).mpr rfl) ((grid_j_exact s _).mpr rfl)
  exact Bool.noConfusion (congrArg Prod.snd he)

-- A sole independent necessary being, isolated from a contingent regress.
abbrev isolatedCModel : Model where
  D := Nat
  R := fun x y => 0 < y ∧ y < x
  sphere := fun _ => True
  marker := fun y => 0 < y

def isoC (x : Nat) : Prop := x ≠ 0
def isoN (x : Nat) : Prop := x = 0

theorem iso_base : LocalBase isolatedCModel isoC isoN := by
  have hb : Basis isolatedCModel := by
    refine ⟨⟨?_, ?_, ?_, ⟨(0 : Nat), trivial⟩⟩,
      ⟨(1 : Nat), (by decide : 0 < (1 : Nat))⟩, ?_⟩
    · intro x hx
      exact Nat.lt_irrefl x hx.2
    · intro x y z hxy hyz
      exact ⟨hyz.1, Nat.lt_trans hyz.2 hxy.2⟩
    · intro x y _
      exact ⟨trivial, trivial⟩
    · intro x hx
      exact ⟨x+1, hx, Nat.lt_succ_self x⟩
  refine ⟨hb, fun _ => trivial, ⟨(1 : Nat), by decide⟩, fun _ => Iff.rfl, ?_⟩
  intro x hx
  exact ⟨x+1, Nat.pos_of_ne_zero hx, Nat.lt_succ_self x⟩

theorem iso_independent : IndependentNecessary isolatedCModel isoN := by
  refine ⟨(0 : Nat), rfl, ?_⟩
  rintro ⟨y, hy⟩
  exact Nat.lt_irrefl 0 hy.1

theorem iso_not_distributed : ¬ Distributed isolatedCModel isoC isoN := by
  intro h
  obtain ⟨y, hy, hr⟩ := h (1 : Nat) (by decide : (1 : Nat) ≠ 0)
  have he : y = 0 := hy.1
  subst y
  exact Nat.not_lt_zero 1 hr.2

theorem mixed_not_independent : ¬ IndependentNecessary regress mixedN := by
  rintro ⟨x, _, hx⟩
  exact hx (regress_every_derived x)

theorem pair_common : Common pair pairC pairN := by
  obtain ⟨y, hy, hi⟩ := positive_target
  have he : y = false := hy
  subst y
  exact ⟨false, ⟨hy, hi⟩, fun x hx => ⟨rfl, hx⟩⟩

theorem strict_chain_witnesses :
    (∃ (m : Model) (C N : m.D → Prop),
      LocalBase m C N ∧ NecessaryExists m N ∧ ¬ IndependentNecessary m N) ∧
    (∃ (m : Model) (C N : m.D → Prop),
      LocalBase m C N ∧ IndependentNecessary m N ∧ ¬ Distributed m C N) ∧
    (∃ (m : Model) (C N : m.D → Prop),
      LocalBase m C N ∧ Distributed m C N ∧ ¬ Common m C N) :=
  ⟨⟨regress, mixedC, mixedN, mixed_base, mixed_has_necessary, mixed_not_independent⟩,
    ⟨isolatedCModel, isoC, isoN, iso_base, iso_independent, iso_not_distributed⟩,
    ⟨grid false, gridC, gridN, grid_base false, grid_distributed false, split_not_common⟩⟩

theorem common_without_uniqueness :
    ∃ (m : Model) (C N : m.D → Prop),
      LocalBase m C N ∧ Common m C N ∧ ¬ UniqueIndependent m N :=
  ⟨grid true, gridC, gridN, grid_base true, shared_common, grid_not_unique true⟩

end OIT.ContingencyTargetAudit

#print axioms OIT.ContingencyTargetAudit.common_distributed
#print axioms OIT.ContingencyTargetAudit.distributed_independent
#print axioms OIT.ContingencyTargetAudit.independent_necessary
#print axioms OIT.ContingencyTargetAudit.independence_root_exact
#print axioms OIT.ContingencyTargetAudit.distributed_on_unique
#print axioms OIT.ContingencyTargetAudit.distributed_on_uniform
#print axioms OIT.ContingencyTargetAudit.independent_on_uniform
#print axioms OIT.ContingencyTargetAudit.uniform_on_unique
#print axioms OIT.ContingencyTargetAudit.grid_base
#print axioms OIT.ContingencyTargetAudit.grid_j_exact
#print axioms OIT.ContingencyTargetAudit.grid_distributed
#print axioms OIT.ContingencyTargetAudit.split_not_common
#print axioms OIT.ContingencyTargetAudit.shared_uniform
#print axioms OIT.ContingencyTargetAudit.shared_common
#print axioms OIT.ContingencyTargetAudit.grid_not_unique
#print axioms OIT.ContingencyTargetAudit.iso_base
#print axioms OIT.ContingencyTargetAudit.iso_independent
#print axioms OIT.ContingencyTargetAudit.iso_not_distributed
#print axioms OIT.ContingencyTargetAudit.mixed_not_independent
#print axioms OIT.ContingencyTargetAudit.pair_common
#print axioms OIT.ContingencyTargetAudit.strict_chain_witnesses
#print axioms OIT.ContingencyTargetAudit.common_without_uniqueness
