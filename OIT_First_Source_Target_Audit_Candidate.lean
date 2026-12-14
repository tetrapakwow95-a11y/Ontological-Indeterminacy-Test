import Mathlib

/-! Exact original OIT core snapshot from OIT_Final_Cohoe_Companion_Candidate.lean, blob 5059852b07c732facbef2fd70445aba308dc4cef. -/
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

/-! VI-6B: target ordering for the existing dependence skeleton.
This is a restricted semantic reconstruction of first-source claims,
not a literal transcription of Aquinas or an account of every kind of
motion. Global coverage is relative to sphere, not the entire domain.
The two roots of the finite fork are both sources of a derived member.
The isolated root in the infinite model need not be a mover. -/
namespace OIT.FirstSourceTargetAudit

def Root (m : Model) (x : m.D) : Prop :=
  m.sphere x ∧ ¬ Derived m x

def AtMostOne (m : Model) : Prop :=
  ∀ x y, Root m x → Root m y → x = y

def UniqueRoot (m : Model) : Prop :=
  Omega m ∧ AtMostOne m

def GlobalRoot (m : Model) : Prop :=
  ∃ x, Root m x ∧ ∀ y, m.sphere y → x = y ∨ m.R x y

theorem global_coverage (m : Model) : GlobalRoot m → BridgeOmega m := by
  rintro ⟨x, hx, hall⟩ y hy
  exact ⟨x, hx.1, hx.2, hall y hy⟩

theorem global_unique (m : Model) : GlobalRoot m → UniqueRoot m := by
  rintro ⟨x, hx, hall⟩
  refine ⟨⟨x, hx⟩, ?_⟩
  intro y z hy hz
  have eq (v : m.D) (hv : Root m v) : x = v := by
    rcases hall v hv.1 with he | hr
    · exact he
    · exact False.elim (hv.2 ⟨x, hr⟩)
  exact (eq y hy).symm.trans (eq z hz)

theorem global_exact (m : Model) :
    GlobalRoot m ↔ UniqueRoot m ∧ BridgeOmega m := by
  constructor
  · intro h
    exact ⟨global_unique m h, global_coverage m h⟩
  · rintro ⟨⟨⟨x, hx⟩, hu⟩, hc⟩
    refine ⟨x, hx, ?_⟩
    intro y hy
    obtain ⟨z, hz, hn, hr⟩ := hc y hy
    have he := hu z x ⟨hz, hn⟩ hx
    subst z
    exact hr

theorem global_on_live_coverage (m : Model) (hs : Skeleton m)
    (hc : BridgeOmega m) :
    GlobalRoot m ↔ AtMostOne m :=
  ⟨fun h => (global_unique m h).2,
    fun h => (global_exact m).mpr ⟨⟨bridge_omega_implies_omega m hs hc, h⟩, hc⟩⟩

theorem unique_on_existence (m : Model) (h : Omega m) :
    UniqueRoot m ↔ AtMostOne m :=
  ⟨fun hu => hu.2, fun hu => ⟨h, hu⟩⟩

theorem global_on_uniqueness (m : Model) (h : UniqueRoot m) :
    GlobalRoot m ↔ BridgeOmega m :=
  ⟨global_coverage m, fun hc => (global_exact m).mpr ⟨h, hc⟩⟩

abbrev fork : Model where
  D := Fin 3
  R := fun x y => x ≠ 2 ∧ y = 2
  sphere := fun _ => True
  marker := fun x => x = 2

theorem fork_basis : Basis fork := by
  refine ⟨⟨?_, ?_, ?_, ⟨0, trivial⟩⟩, ⟨2, rfl⟩, ?_⟩
  · intro x h
    exact h.1 h.2
  · intro x y z hxy hyz
    exact False.elim (hyz.1 hxy.2)
  · intro x y _
    exact ⟨trivial, trivial⟩
  · intro x hx
    exact ⟨(0 : Fin 3), (by decide : (0 : Fin 3) ≠ 2), hx⟩

theorem fork_root_exact (x : Fin 3) : Root fork x ↔ x ≠ 2 := by
  constructor
  · intro h he
    exact h.2 ⟨(0 : Fin 3), (by decide : (0 : Fin 3) ≠ 2), he⟩
  · intro h
    refine ⟨trivial, ?_⟩
    rintro ⟨y, hy⟩
    exact h hy.2

theorem fork_coverage : BridgeOmega fork := by
  intro x _
  by_cases h : x = 2
  · have hr := (fork_root_exact 0).mpr (by decide : (0 : Fin 3) ≠ 2)
    exact ⟨0, hr.1, hr.2, Or.inr ⟨(by decide : (0 : Fin 3) ≠ 2), h⟩⟩
  · have hr := (fork_root_exact x).mpr h
    exact ⟨x, hr.1, hr.2, Or.inl rfl⟩

theorem fork_not_unique : ¬ UniqueRoot fork := by
  intro h
  have h01 := h.2 0 1 ((fork_root_exact 0).mpr (by decide))
    ((fork_root_exact 1).mpr (by decide : (1 : Fin 3) ≠ 2))
  exact (by decide : (0 : Fin 3) ≠ 1) h01

abbrev isolated : Model where
  D := Nat
  R := fun x y => 0 < y ∧ y < x
  sphere := fun _ => True
  marker := fun y => 0 < y

theorem isolated_basis : Basis isolated := by
  refine ⟨⟨?_, ?_, ?_, ⟨0, trivial⟩⟩, ⟨(1 : Nat), (by decide : 0 < (1 : Nat))⟩, ?_⟩
  · intro x h
    exact Nat.lt_irrefl x h.2
  · intro x y z hxy hyz
    exact ⟨hyz.1, Nat.lt_trans hyz.2 hxy.2⟩
  · intro x y _
    exact ⟨trivial, trivial⟩
  · intro x hx
    exact ⟨x + 1, hx, Nat.lt_succ_self x⟩

theorem isolated_root_exact (x : Nat) : Root isolated x ↔ x = 0 := by
  constructor
  · intro h
    by_contra hn
    have hp : 0 < x := Nat.pos_of_ne_zero hn
    exact h.2 ⟨x + 1, hp, Nat.lt_succ_self x⟩
  · intro h
    subst x
    refine ⟨trivial, ?_⟩
    rintro ⟨y, hy⟩
    exact Nat.lt_irrefl 0 hy.1

theorem isolated_unique : UniqueRoot isolated := by
  refine ⟨⟨0, (isolated_root_exact 0).mpr rfl⟩, ?_⟩
  intro x y hx hy
  exact ((isolated_root_exact x).mp hx).trans ((isolated_root_exact y).mp hy).symm

theorem isolated_not_coverage : ¬ BridgeOmega isolated := by
  intro h
  obtain ⟨z, hz, hn, hr⟩ := h 1 trivial
  have he := (isolated_root_exact z).mp ⟨hz, hn⟩
  subst z
  rcases hr with he | hr
  · exact (by decide : (0 : Nat) ≠ 1) he
  · exact Nat.not_lt_zero 1 hr.2

theorem pair_global : GlobalRoot pair := by
  refine ⟨false, ⟨trivial, ?_⟩, ?_⟩
  · rintro ⟨x, hx⟩
    exact Bool.noConfusion hx.2
  · intro y _
    cases y
    · exact Or.inl rfl
    · exact Or.inr ⟨rfl, rfl⟩

theorem unique_coverage_incomparable :
    (∃ m : Model, Basis m ∧ UniqueRoot m ∧ ¬ BridgeOmega m) ∧
    (∃ m : Model, Basis m ∧ BridgeOmega m ∧ ¬ UniqueRoot m) :=
  ⟨⟨isolated, isolated_basis, isolated_unique, isolated_not_coverage⟩,
    ⟨fork, fork_basis, fork_coverage, fork_not_unique⟩⟩

theorem coverage_does_not_entail_global :
    Indeterminate (fun m => Basis m ∧ BridgeOmega m) GlobalRoot :=
  two_models _ _ fork pair ⟨fork_basis, fork_coverage⟩
    ⟨pair_basis, global_coverage pair pair_global⟩
    (fun h => fork_not_unique (global_unique fork h)) pair_global

theorem uniqueness_does_not_entail_global :
    Indeterminate (fun m => Basis m ∧ UniqueRoot m) GlobalRoot :=
  two_models _ _ isolated pair ⟨isolated_basis, isolated_unique⟩
    ⟨pair_basis, global_unique pair pair_global⟩
    (fun h => isolated_not_coverage (global_coverage isolated h)) pair_global

end OIT.FirstSourceTargetAudit

#print axioms OIT.FirstSourceTargetAudit.global_coverage
#print axioms OIT.FirstSourceTargetAudit.global_unique
#print axioms OIT.FirstSourceTargetAudit.global_exact
#print axioms OIT.FirstSourceTargetAudit.global_on_live_coverage
#print axioms OIT.FirstSourceTargetAudit.unique_on_existence
#print axioms OIT.FirstSourceTargetAudit.global_on_uniqueness
#print axioms OIT.FirstSourceTargetAudit.fork_basis
#print axioms OIT.FirstSourceTargetAudit.fork_root_exact
#print axioms OIT.FirstSourceTargetAudit.fork_coverage
#print axioms OIT.FirstSourceTargetAudit.fork_not_unique
#print axioms OIT.FirstSourceTargetAudit.isolated_basis
#print axioms OIT.FirstSourceTargetAudit.isolated_root_exact
#print axioms OIT.FirstSourceTargetAudit.isolated_unique
#print axioms OIT.FirstSourceTargetAudit.isolated_not_coverage
#print axioms OIT.FirstSourceTargetAudit.pair_global
#print axioms OIT.FirstSourceTargetAudit.unique_coverage_incomparable
#print axioms OIT.FirstSourceTargetAudit.coverage_does_not_entail_global
#print axioms OIT.FirstSourceTargetAudit.uniqueness_does_not_entail_global
