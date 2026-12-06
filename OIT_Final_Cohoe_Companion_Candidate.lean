import Mathlib

/- V5 reconstructed, single-file repair. Changes are proof-script only;
   original theorem statements are retained. Historical V5 repair; see V14 audit below. -/

/- OIT: revised Lean 4 audit after second compiler diagnostics (v3).
   Historical v3 stage, incorporated into the subsequently checked V14 file.
   Semantic embedding of the first-order dependence skeleton in Lean's
   metatheory. Nat and Bool are model domains, not object-language axioms.
   No custom axioms, sorry, or admitted theorems. -/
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

/- OIT extension: materialism and experimental Hegelian reconstructions.
   Revision 2: explicit concrete domains and reducible model definitions.
   Historical extension stage, incorporated into V14.
   M, K, C and O are additional interpretations on the original Model.
   None of these definitions is asserted to capture every philosophical reading. -/
namespace OIT
namespace Extension

def MAT (m : Model) (M : m.D → Prop) : Prop := ∀ x, M x

def BM (m : Model) (M : m.D → Prop) : Prop :=
  ∀ x, ¬ M x → ∃ y, M y ∧ m.R y x

def CM (m : Model) (M : m.D → Prop) : Prop :=
  ∀ x, ¬ Derived m x → M x

theorem mat_implies_bm (m : Model) (M : m.D → Prop)
    (h : MAT m M) : BM m M := by
  intro x hn
  exact (hn (h x)).elim

theorem bm_implies_cm (m : Model) (M : m.D → Prop)
    (h : BM m M) : CM m M := by
  classical
  intro x hx
  apply Classical.byContradiction
  intro hn
  obtain ⟨y, _, hr⟩ := h x hn
  exact hx ⟨y, hr⟩

theorem cm_with_coverage_implies_bm (m : Model) (M : m.D → Prop)
    (hs : Skeleton m) (hc : CM m M) (hb : BridgeOmega m) : BM m M := by
  classical
  intro x hn
  have hd : Derived m x := by
    apply Classical.byContradiction
    intro hnd
    exact hn (hc x hnd)
  obtain ⟨u, hu⟩ := hd
  have hsp := (hs.2.2.1 u x hu).2
  obtain ⟨z, _, hnd, hrel⟩ := hb x hsp
  have hm := hc z hnd
  refine ⟨z, hm, ?_⟩
  rcases hrel with heq | hr
  · subst z
    exact (hn hm).elim
  · exact hr

theorem bm_iff_cm_with_coverage (m : Model) (M : m.D → Prop)
    (hs : Skeleton m) (hb : BridgeOmega m) : BM m M ↔ CM m M := by
  exact ⟨bm_implies_cm m M, fun hc => cm_with_coverage_implies_bm m M hs hc hb⟩

-- The same original two-element model admits both interpretations of M.
theorem materialism_independent :
    (¬ ∀ (m : Model) (M : m.D → Prop), Basis m → Omega m → MAT m M) ∧
    (¬ ∀ (m : Model) (M : m.D → Prop), Basis m → Omega m → ¬ MAT m M) := by
  constructor
  · intro h
    exact h pair (fun _ => False) pair_basis pair_omega false
  · intro h
    exact h pair (fun _ => True) pair_basis pair_omega (fun _ => True.intro)

-- Nontrivial BM: a material source and a nonmaterial dependent.
theorem pair_bm : BM pair (fun x => x = false) := by
  intro x hx
  cases x with
  | false => exact (hx rfl).elim
  | true => exact ⟨false, rfl, rfl, rfl⟩

theorem pair_not_mat : ¬ MAT pair (fun x => x = false) := by
  intro h
  have hbad := h true
  change true = false at hbad
  cases hbad

theorem bm_not_implies_mat :
    ¬ ∀ (m : Model) (M : m.D → Prop), Basis m → BM m M → MAT m M := by
  intro h
  exact pair_not_mat (h pair (fun x => x = false) pair_basis pair_bm)

-- The regress also admits material dependence with both kinds of entity.
theorem regress_bm : BM regress (fun (x : Nat) => Nat.zero < x) := by
  intro x _
  exact ⟨Nat.succ x, Nat.zero_lt_succ x, Nat.lt_succ_self x⟩

theorem bm_does_not_force_source :
    (¬ ∀ (m : Model) (M : m.D → Prop), Basis m → BM m M → Omega m) ∧
    (¬ ∀ (m : Model) (M : m.D → Prop), Basis m → BM m M → ¬ Omega m) := by
  constructor
  · intro h
    exact regress_no_omega (h regress (fun (x : Nat) => Nat.zero < x) regress_basis regress_bm)
  · intro h
    exact h pair (fun x => x = false) pair_basis pair_bm pair_omega

-- 0 is an isolated material source; positive naturals form a nonmaterial regress.
abbrev isolatedRegress : Model where
  D := Nat
  R := fun u v => 0 < v ∧ v < u
  sphere := fun _ => True
  marker := fun v => 0 < v

theorem isolated_basis : Basis isolatedRegress := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v hv
    change 0 < v ∧ v < v at hv
    exact (Nat.lt_irrefl v) hv.2
  · intro u v w huv hvw
    change 0 < v ∧ v < u at huv
    change 0 < w ∧ w < v at hvw
    exact ⟨hvw.1, Nat.lt_trans hvw.2 huv.2⟩
  · intro u v h
    exact ⟨True.intro, True.intro⟩
  · exact ⟨Nat.zero, True.intro⟩
  · exact ⟨Nat.succ Nat.zero, Nat.zero_lt_succ Nat.zero⟩
  · intro v hv
    exact ⟨Nat.succ v, hv, Nat.lt_succ_self v⟩

theorem isolated_omega : Omega isolatedRegress := by
  refine ⟨Nat.zero, True.intro, ?_⟩
  rintro ⟨u, hu⟩
  change 0 < 0 ∧ 0 < u at hu
  exact (Nat.lt_irrefl 0) hu.1

theorem isolated_cm : CM isolatedRegress (fun (x : Nat) => x = Nat.zero) := by
  intro x hx
  change (x : Nat) = Nat.zero
  cases x with
  | zero => rfl
  | succ n =>
    exact (hx ⟨Nat.succ (Nat.succ n), Nat.zero_lt_succ n,
      Nat.lt_succ_self (Nat.succ n)⟩).elim

theorem isolated_not_bm : ¬ BM isolatedRegress (fun (x : Nat) => x = Nat.zero) := by
  intro h
  have hn : ¬ (1 : Nat) = 0 := by decide
  obtain ⟨y, hy, hr⟩ := h (Nat.succ Nat.zero) hn
  change (y : Nat) = Nat.zero at hy
  change (0 : Nat) < 1 ∧ 1 < (y : Nat) at hr
  have hlt : (1 : Nat) < (y : Nat) := hr.2
  rw [hy] at hlt
  exact (Nat.not_lt_zero _) hlt

theorem cm_not_implies_bm_even_with_source :
    ¬ ∀ (m : Model) (M : m.D → Prop), Basis m → Omega m → CM m M → BM m M := by
  intro h
  exact isolated_not_bm (h isolatedRegress (fun (x : Nat) => x = Nat.zero)
    isolated_basis isolated_omega isolated_cm)

-- 0 is a source of every positive natural, which still form a regress.
abbrev rootedRegress : Model where
  D := Nat
  R := fun u v => (u = 0 ∧ 0 < v) ∨ (0 < v ∧ v < u)
  sphere := fun _ => True
  marker := fun v => 0 < v

def HasRegress (m : Model) : Prop :=
  ∃ f : Nat → m.D, ∀ n, m.R (f (n + 1)) (f n)

theorem rooted_basis : Basis rootedRegress := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v h
    change ((v : Nat) = 0 ∧ 0 < (v : Nat)) ∨ (0 < (v : Nat) ∧ (v : Nat) < (v : Nat)) at h
    rcases h with ⟨hv0, hv⟩ | ⟨_, hvv⟩
    · have h00 : (0 : Nat) < 0 := hv0 ▸ hv
      exact Nat.lt_irrefl 0 h00
    · exact (Nat.lt_irrefl _) hvv
  · intro u v w huv hvw
    change ((u : Nat) = 0 ∧ 0 < (v : Nat)) ∨ (0 < (v : Nat) ∧ (v : Nat) < (u : Nat)) at huv
    change ((v : Nat) = 0 ∧ 0 < (w : Nat)) ∨ (0 < (w : Nat) ∧ (w : Nat) < (v : Nat)) at hvw
    change ((u : Nat) = 0 ∧ 0 < (w : Nat)) ∨ (0 < (w : Nat) ∧ (w : Nat) < (u : Nat))
    rcases hvw with ⟨hv0, hw⟩ | ⟨hw, hwv⟩
    · rcases huv with ⟨_, hv⟩ | ⟨hv, _⟩
      · have h00 : (0 : Nat) < 0 := hv0 ▸ hv
        exact (Nat.lt_irrefl 0 h00).elim
      · have h00 : (0 : Nat) < 0 := hv0 ▸ hv
        exact (Nat.lt_irrefl 0 h00).elim
    · rcases huv with ⟨hu0, _⟩ | ⟨_, hvu⟩
      · exact Or.inl ⟨hu0, hw⟩
      · exact Or.inr ⟨hw, Nat.lt_trans hwv hvu⟩
  · intro u v h
    exact ⟨True.intro, True.intro⟩
  · exact ⟨Nat.zero, True.intro⟩
  · exact ⟨Nat.succ Nat.zero, Nat.zero_lt_succ Nat.zero⟩
  · intro v hv
    exact ⟨Nat.zero, Or.inl ⟨rfl, hv⟩⟩

theorem rooted_zero_underived : ¬ Derived rootedRegress Nat.zero := by
  rintro ⟨u, hu⟩
  change ((u : Nat) = 0 ∧ (0 : Nat) < 0) ∨ ((0 : Nat) < 0 ∧ 0 < (u : Nat)) at hu
  rcases hu with ⟨_, h00⟩ | ⟨h00, _⟩
  · exact (Nat.lt_irrefl 0) h00
  · exact (Nat.lt_irrefl 0) h00

theorem rooted_coverage : BridgeOmega rootedRegress := by
  intro v _
  refine ⟨Nat.zero, True.intro, rooted_zero_underived, ?_⟩
  cases v with
  | zero => exact Or.inl rfl
  | succ n => exact Or.inr (Or.inl ⟨rfl, Nat.zero_lt_succ n⟩)

theorem rooted_has_regress : HasRegress rootedRegress := by
  refine ⟨fun n => Nat.succ n, ?_⟩
  intro n
  exact Or.inr ⟨Nat.zero_lt_succ n, Nat.lt_succ_self (Nat.succ n)⟩

theorem material_source_coverage_allows_regress :
    Basis rootedRegress ∧ MAT rootedRegress (fun _ => True) ∧
      BridgeOmega rootedRegress ∧ HasRegress rootedRegress :=
  ⟨rooted_basis, fun _ => True.intro, rooted_coverage, rooted_has_regress⟩

-- Causal closure is distinct from ontological dependence.
def K1 (m : Model) (M : m.D → Prop) (C : m.D → m.D → Prop) : Prop :=
  ∀ x, (M x ∧ ∃ y, C y x) → ∃ z, M z ∧ C z x

def K2 (m : Model) (M : m.D → Prop) (C : m.D → m.D → Prop) : Prop :=
  ∀ x y, M y ∧ C x y → M x

theorem strong_closure_implies_weak (m : Model) (M : m.D → Prop)
    (C : m.D → m.D → Prop) (h : K2 m M C) : K1 m M C := by
  rintro x ⟨hm, y, hy⟩
  exact ⟨y, h y x ⟨hm, hy⟩, hy⟩

theorem closure_with_transfer (m : Model) (M : m.D → Prop)
    (C : m.D → m.D → Prop) (hc : K2 m M C)
    (ht : ∀ x y, m.R x y → C x y) :
    ∀ x y, m.R x y ∧ M y → M x := by
  rintro x y ⟨hr, hm⟩
  exact hc x y ⟨hm, ht x y hr⟩

-- Nonvacuous causal closure countermodel: 0 nonmaterial, 1 and 2 material.
abbrev causalExample : Model where
  D := Fin 3
  R := fun u v => (u = 0 ∨ u = 1) ∧ v = 2
  sphere := fun _ => True
  marker := fun v => v = 2

def causalM (v : Fin 3) : Prop := v ≠ 0

def causalC (u v : Fin 3) : Prop := u = 1 ∧ v = 2

theorem causal_basis : Basis causalExample := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v hv
    change (v = 0 ∨ v = 1) ∧ v = 2 at hv
    rcases hv with ⟨h | h, he⟩
    · exact (by decide : (0 : Fin 3) ≠ 2) (h.symm.trans he)
    · exact (by decide : (1 : Fin 3) ≠ 2) (h.symm.trans he)
  · intro u v w huv hvw
    change (u = 0 ∨ u = 1) ∧ v = 2 at huv
    change (v = 0 ∨ v = 1) ∧ w = 2 at hvw
    rcases hvw.1 with h | h
    · exact ((by decide : (2 : Fin 3) ≠ 0) (huv.2.symm.trans h)).elim
    · exact ((by decide : (2 : Fin 3) ≠ 1) (huv.2.symm.trans h)).elim
  · intro u v h
    exact ⟨True.intro, True.intro⟩
  · exact ⟨0, True.intro⟩
  · exact ⟨2, rfl⟩
  · intro v hv
    exact ⟨0, Or.inl rfl, hv⟩

theorem causal_closed : K2 causalExample causalM causalC := by
  rintro x y ⟨_, hx, _⟩
  change x ≠ 0
  change x = 1 at hx
  subst x
  exact (by decide : (1 : Fin 3) ≠ 0)

theorem causal_nonmaterial_source :
    ∃ x, ¬ causalM x ∧ ¬ Derived causalExample x ∧
      ∃ y, causalM y ∧ causalExample.R x y := by
  refine ⟨0, ?_, ?_, 2, ?_, Or.inl rfl, rfl⟩
  · intro h
    exact h rfl
  · rintro ⟨u, hu⟩
    change (u = 0 ∨ u = 1) ∧ (0 : Fin 3) = 2 at hu
    exact (by decide : (0 : Fin 3) ≠ 2) hu.2
  · exact (by decide : (2 : Fin 3) ≠ 0)

theorem causal_closure_allows_nonmaterial_ground :
    Basis causalExample ∧ K2 causalExample causalM causalC ∧
      (∃ x y, causalC x y) ∧
      (∃ x, ¬ causalM x ∧ ¬ Derived causalExample x ∧
        ∃ y, causalM y ∧ causalExample.R x y) :=
  ⟨causal_basis, causal_closed, ⟨1, 2, rfl, rfl⟩, causal_nonmaterial_source⟩

-- PSR is an ontological proxy with a primitive contingency predicate K.
def PSR (m : Model) (K : m.D → Prop) : Prop := ∀ x, K x → Derived m x

def AllMaterialContingent (m : Model) (M K : m.D → Prop) : Prop :=
  ∀ x, M x → K x

theorem psr_nonmaterial_source (m : Model) (M K : m.D → Prop)
    (hp : PSR m K) (hh : AllMaterialContingent m M K) (ho : Omega m) :
    ∃ x, m.sphere x ∧ ¬ Derived m x ∧ ¬ M x := by
  obtain ⟨x, hs, hn⟩ := ho
  exact ⟨x, hs, hn, fun hm => hn (hp x (hh x hm))⟩

theorem psr_materialism_incompatible (m : Model) (M K : m.D → Prop)
    (hp : PSR m K) (hh : AllMaterialContingent m M K)
    (ho : Omega m) (hm : MAT m M) : False := by
  obtain ⟨x, _, _, hn⟩ := psr_nonmaterial_source m M K hp hh ho
  exact hn (hm x)

theorem psr_material_noncontingent_source (m : Model) (M K : m.D → Prop)
    (hp : PSR m K) (hm : MAT m M) (ho : Omega m) :
    ∃ x, m.sphere x ∧ ¬ Derived m x ∧ M x ∧ ¬ K x := by
  obtain ⟨x, hs, hn⟩ := ho
  exact ⟨x, hs, hn, hm x, fun hk => hn (hp x hk)⟩

-- Experimental Hegelian reconstructions, not textual attributions.
def SymmetricOpposition (m : Model) (O : m.D → m.D → Prop) : Prop :=
  ∀ x y, O x y → O y x

def UniversalOpposition (m : Model) (O : m.D → m.D → Prop) : Prop :=
  ∀ x, ∃ y, O x y

def Synthesis (m : Model) (O : m.D → m.D → Prop) : Prop :=
  ∀ x y, O x y → ∃ z, m.R x z ∧ m.R y z

theorem opposition_as_dependence_incompatible (m : Model)
    (O : m.D → m.D → Prop) (hs : Skeleton m)
    (he : ∃ x y, O x y) (hy : SymmetricOpposition m O)
    (ht : ∀ x y, O x y → m.R x y) : False := by
  obtain ⟨x, y, hxy⟩ := he
  exact hs.1 x (hs.2.1 x y x (ht x y hxy) (ht y x (hy x y hxy)))

theorem synthesis_no_terminal (m : Model) (O : m.D → m.D → Prop)
    (hu : UniversalOpposition m O) (hs : Synthesis m O) :
    ∀ x, ∃ z, m.R x z := by
  intro x
  obtain ⟨y, hy⟩ := hu x
  obtain ⟨z, hz, _⟩ := hs x y hy
  exact ⟨z, hz⟩

theorem terminal_absolute_incompatible (m : Model) (O : m.D → m.D → Prop)
    (hu : UniversalOpposition m O) (hs : Synthesis m O)
    (a : m.D) (ha : ∀ z, ¬ m.R a z) : False := by
  obtain ⟨z, hz⟩ := synthesis_no_terminal m O hu hs a
  exact ha z hz

theorem universal_production_no_source (m : Model) (O : m.D → m.D → Prop)
    (h : ∀ z, ∃ x y, O x y ∧ m.R x z ∧ m.R y z) : ¬ Omega m := by
  rintro ⟨z, _, hn⟩
  obtain ⟨x, y, _, hx, _⟩ := h z
  exact hn ⟨x, hx⟩

def UniversalGround (m : Model) (a : m.D) : Prop :=
  ∀ x, x ≠ a → m.R a x

theorem universal_ground_underived (m : Model) (hs : Skeleton m)
    (a : m.D) (ha : UniversalGround m a) : ¬ Derived m a := by
  rintro ⟨x, hx⟩
  have hne : x ≠ a := by
    intro he
    subst x
    exact hs.1 a hx
  exact hs.1 a (hs.2.1 a x a (ha x hne) hx)

theorem absolute_ground_result_incompatible (m : Model)
    (O : m.D → m.D → Prop) (hs : Skeleton m) (a : m.D)
    (hg : UniversalGround m a)
    (hr : ∃ x y, O x y ∧ m.R x a ∧ m.R y a) : False := by
  obtain ⟨x, y, _, hx, _⟩ := hr
  exact universal_ground_underived m hs a hg ⟨x, hx⟩


end Extension
end OIT


/-! # OIT v4: dyadic relation encoding (historical module)

The v3 source above is preserved verbatim. This module addresses Extension V
of OIT_Formal_Audit_v4.md, not the full undecidability metatheorem.
It gives a tagged height-two model, exact relation recovery, and a semantic
translation lemma for a small de Bruijn first-order language.
No new object-language predicate is needed in the encoded relation.
The effective syntactic expansion is supplied by V6 and later modules;
the unconditional undecidability theorem is supplied by V14.
AI-assisted source; independent reproduction and review remain required.
-/
namespace OIT
namespace DyadicV4

abbrev Arc (X : Type) (G : X → X → Prop) :=
  { xy : X × X // G xy.1 xy.2 }

inductive Lower (X : Type) (G : X → X → Prop) where
  | vertex : X → Lower X G
  | arc : Arc X G → Lower X G
  | srcTag : Lower X G
  | dstTag : Lower X G

inductive Upper (X : Type) (G : X → X → Prop) where
  | vertexTag : Upper X G
  | arcTag : Upper X G
  | srcSlot : Arc X G → Upper X G
  | dstSlot : Arc X G → Upper X G

abbrev Node (X : Type) (G : X → X → Prop) := Sum (Lower X G) (Upper X G)

def incidence {X : Type} {G : X → X → Prop} : Lower X G → Upper X G → Prop
  | .vertex _, .vertexTag => True
  | .arc _, .arcTag => True
  | .vertex x, .srcSlot e => x = e.val.1
  | .vertex x, .dstSlot e => x = e.val.2
  | .arc e, .srcSlot f => e = f
  | .arc e, .dstSlot f => e = f
  | .srcTag, .srcSlot _ => True
  | .dstTag, .dstSlot _ => True
  | _, _ => False

def adj {X : Type} {G : X → X → Prop} : Node X G → Node X G → Prop
  | .inl l, .inr u => incidence l u
  | _, _ => False

def vertex {X : Type} (G : X → X → Prop) (x : X) : Node X G :=
  .inl (.vertex x)
def aTag {X : Type} (G : X → X → Prop) : Node X G := .inr .vertexTag
def bTag {X : Type} (G : X → X → Prop) : Node X G := .inr .arcTag
def sTag {X : Type} (G : X → X → Prop) : Node X G := .inl .srcTag
def tTag {X : Type} (G : X → X → Prop) : Node X G := .inl .dstTag

def encoded {X : Type} (G : X → X → Prop) : Model where
  D := Node X G
  R := adj
  sphere := fun _ => True
  marker := fun z => z = aTag G

theorem adj_irrefl {X : Type} {G : X → X → Prop} (v : Node X G) : ¬ adj v v := by
  cases v <;> simp [adj]

theorem adj_no_chain {X : Type} {G : X → X → Prop}
    {u v w : Node X G} (h₁ : adj u v) (h₂ : adj v w) : False := by
  cases v with
  | inl l => cases u <;> simp [adj] at h₁
  | inr r => cases w <;> simp [adj] at h₂

theorem encoded_basis {X : Type} (G : X → X → Prop) (hn : Nonempty X) :
    Basis (encoded G) := by
  obtain ⟨x⟩ := hn
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v
    exact adj_irrefl v
  · intro u v w huv hvw
    exact (adj_no_chain huv hvw).elim
  · intro u v h
    exact ⟨True.intro, True.intro⟩
  · exact ⟨vertex G x, True.intro⟩
  · exact ⟨aTag G, rfl⟩
  · intro v h
    change v = aTag G at h
    subst v
    exact ⟨vertex G x, True.intro⟩

theorem encoded_coverage {X : Type} (G : X → X → Prop) :
    BridgeOmega (encoded G) := by
  classical
  intro v hv
  by_cases hd : Derived (encoded G) v
  · obtain ⟨u, hu⟩ := hd
    refine ⟨u, True.intro, ?_, Or.inr hu⟩
    rintro ⟨w, hw⟩
    exact adj_no_chain hw hu
  · exact ⟨v, True.intro, hd, Or.inl rfl⟩

-- The parameters a,b,s,t are ordinary domain elements, not predicate symbols.
def decode {Y : Type} (R : Y → Y → Prop) (b s t x y : Y) : Prop :=
  ∃ e p q, R e b ∧ R x p ∧ R e p ∧ R s p ∧
    R y q ∧ R e q ∧ R t q

theorem vertex_injective {X : Type} (G : X → X → Prop) :
    Function.Injective (vertex G) := by
  intro x y h
  simpa [vertex] using h

theorem vertex_domain {X : Type} (G : X → X → Prop) (v : Node X G) :
    adj v (aTag G) ↔ ∃ x, vertex G x = v := by
  cases v with
  | inl l =>
    cases l <;> simp [adj, incidence, aTag, vertex]
  | inr u => simp [adj, aTag, vertex]

theorem arc_domain {X : Type} (G : X → X → Prop) (v : Node X G) :
    adj v (bTag G) ↔ ∃ e : Arc X G, v = Sum.inl (Lower.arc e) := by
  cases v with
  | inl l => cases l <;> simp [adj, incidence, bTag]
  | inr u => simp [adj, bTag]

theorem src_slot_of_tag {X : Type} (G : X → X → Prop) (v : Node X G)
    (h : adj (sTag G) v) : ∃ e : Arc X G, v = Sum.inr (Upper.srcSlot e) := by
  cases v with
  | inl l => simp [adj, sTag] at h
  | inr u => cases u <;> simp_all [adj, incidence, sTag]

theorem dst_slot_of_tag {X : Type} (G : X → X → Prop) (v : Node X G)
    (h : adj (tTag G) v) : ∃ e : Arc X G, v = Sum.inr (Upper.dstSlot e) := by
  cases v with
  | inl l => simp [adj, tTag] at h
  | inr u => cases u <;> simp_all [adj, incidence, tTag]

-- Exact recovery includes loops, opposite directed edges, and empty relations.
theorem decode_iff {X : Type} (G : X → X → Prop) (x y : X) :
    decode adj (bTag G) (sTag G) (tTag G) (vertex G x) (vertex G y) ↔ G x y := by
  constructor
  · rintro ⟨e, p, q, heb, hxp, hep, hsp, hyq, heq, htq⟩
    obtain ⟨k, rfl⟩ := (arc_domain G e).mp heb
    obtain ⟨l, rfl⟩ := src_slot_of_tag G p hsp
    obtain ⟨r, rfl⟩ := dst_slot_of_tag G q htq
    have hkl : k = l := by simpa [adj, incidence] using hep
    have hkr : k = r := by simpa [adj, incidence] using heq
    subst l
    subst r
    have hx : x = k.val.1 := by simpa [adj, incidence, vertex] using hxp
    have hy : y = k.val.2 := by simpa [adj, incidence, vertex] using hyq
    rw [hx, hy]
    exact k.property
  · intro h
    let k : Arc X G := ⟨(x, y), h⟩
    refine ⟨Sum.inl (Lower.arc k), Sum.inr (Upper.srcSlot k),
      Sum.inr (Upper.dstSlot k), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [adj, incidence, bTag, sTag, tTag, vertex, k]

-- A small first-order syntax. Variables are de Bruijn indices; bot, imp and
-- all suffice classically for the remaining Boolean connectives/quantifiers.
inductive Formula where
  | rel : Nat → Nat → Formula
  | equal : Nat → Nat → Formula
  | bot : Formula
  | imp : Formula → Formula → Formula
  | all : Formula → Formula

def push {X : Type} (x : X) (ρ : Nat → X) : Nat → X
  | 0 => x
  | n + 1 => ρ n

def Eval {X : Type} (G : X → X → Prop) (ρ : Nat → X) : Formula → Prop
  | .rel i j => G (ρ i) (ρ j)
  | .equal i j => ρ i = ρ j
  | .bot => False
  | .imp f g => Eval G ρ f → Eval G ρ g
  | .all f => ∀ x, Eval G (push x ρ) f

-- A semantic relativization; the target syntax AST is constructed in V6.
def EvalOn {Y : Type} (V : Y → Prop) (H : Y → Y → Prop)
    (ρ : Nat → Y) : Formula → Prop
  | .rel i j => H (ρ i) (ρ j)
  | .equal i j => ρ i = ρ j
  | .bot => False
  | .imp f g => EvalOn V H ρ f → EvalOn V H ρ g
  | .all f => ∀ y, V y → EvalOn V H (push y ρ) f

theorem push_map {X Y : Type} (i : X → Y) (x : X) (ρ : Nat → X) :
    (fun n => i (push x ρ n)) = push (i x) (fun n => i (ρ n)) := by
  funext n
  cases n <;> rfl

-- Truth preservation under an injective map whose image is exactly V.
theorem eval_iff {X Y : Type} (G : X → X → Prop) (V : Y → Prop)
    (H : Y → Y → Prop) (i : X → Y) (hi : Function.Injective i)
    (hV : ∀ y, V y ↔ ∃ x, i x = y)
    (hG : ∀ x y, H (i x) (i y) ↔ G x y) :
    ∀ (f : Formula) (ρ : Nat → X),
      Eval G ρ f ↔ EvalOn V H (fun n => i (ρ n)) f := by
  intro f
  induction f with
  | rel a b =>
    intro ρ
    exact (hG (ρ a) (ρ b)).symm
  | equal a b =>
    intro ρ
    exact ⟨fun h => congrArg i h, fun h => hi h⟩
  | bot => intro ρ; rfl
  | imp f g ihf ihg =>
    intro ρ
    change (Eval G ρ f → Eval G ρ g) ↔
      (EvalOn V H (fun n => i (ρ n)) f → EvalOn V H (fun n => i (ρ n)) g)
    constructor
    · intro h hf
      exact (ihg ρ).mp (h ((ihf ρ).mpr hf))
    · intro h hf
      exact (ihg ρ).mpr (h ((ihf ρ).mp hf))
  | all f ih =>
    intro ρ
    change (∀ x, Eval G (push x ρ) f) ↔
      (∀ y, V y → EvalOn V H (push y (fun n => i (ρ n))) f)
    constructor
    · intro h y hy
      obtain ⟨x, rfl⟩ := (hV y).mp hy
      rw [← push_map i x ρ]
      exact (ih (push x ρ)).mp (h x)
    · intro h x
      apply (ih (push x ρ)).mpr
      rw [push_map i x ρ]
      exact h (i x) ((hV (i x)).mpr ⟨x, rfl⟩)

theorem encoded_eval_iff {X : Type} (G : X → X → Prop)
    (f : Formula) (ρ : Nat → X) :
    Eval G ρ f ↔ EvalOn (fun v => adj v (aTag G))
      (decode adj (bTag G) (sTag G) (tTag G)) (fun n => vertex G (ρ n)) f :=
  eval_iff G _ _ (vertex G) (vertex_injective G) (vertex_domain G)
    (decode_iff G) f ρ

-- Satisfaction at an assignment; this also applies to closed formulas.
def GraphSat (f : Formula) : Prop :=
  ∃ (X : Type) (G : X → X → Prop) (ρ : Nat → X), Eval G ρ f

def ModelSat (f : Formula) : Prop :=
  ∃ (m : Model) (a b s t : m.D) (ρ : Nat → m.D),
    Basis m ∧ BridgeOmega m ∧ (∀ n, m.R (ρ n) a) ∧
      EvalOn (fun v => m.R v a) (decode m.R b s t) ρ f

-- Semantic equisatisfiability, with coverage retained. The reverse direction
-- needs no assumption that the ambient model was built by encoded.
theorem semantic_equisatisfiability (f : Formula) : GraphSat f ↔ ModelSat f := by
  constructor
  · rintro ⟨X, G, ρ, hf⟩
    refine ⟨encoded G, aTag G, bTag G, sTag G, tTag G,
      (fun n => vertex G (ρ n)), encoded_basis G ⟨ρ 0⟩,
      encoded_coverage G, ?_, ?_⟩
    · intro n
      exact True.intro
    · exact (encoded_eval_iff G f ρ).mp hf
  · rintro ⟨m, a, b, s, t, ρ, hb, hc, hρ, hf⟩
    let X := {v : m.D // m.R v a}
    let i : X → m.D := fun x => x.val
    let G : X → X → Prop := fun x y => decode m.R b s t (i x) (i y)
    let σ : Nat → X := fun n => ⟨ρ n, hρ n⟩
    have hi : Function.Injective i := by
      intro x y h
      exact Subtype.ext h
    have hV : ∀ y, m.R y a ↔ ∃ x : X, i x = y := by
      intro y
      constructor
      · intro hy
        exact ⟨⟨y, hy⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        exact x.property
    have hG : ∀ x y, decode m.R b s t (i x) (i y) ↔ G x y := by
      intro x y
      rfl
    refine ⟨X, G, σ, ?_⟩
    apply (eval_iff G (fun v => m.R v a) (decode m.R b s t) i hi hV hG f σ).mpr
    exact hf

-- Audit targets. These report dependencies only if the file elaborates.

end DyadicV4
end OIT


/- OIT V5 Semantic Audit — reconstructed command block.
   Requires the preceding OIT definitions and proofs. -/

#check OIT.lemma1_omega
#check OIT.lemma1_phi
#check OIT.bridge_omega_implies_bridge_p
#check OIT.section45_counterexample
#check OIT.corrected_criterion
#check OIT.Extension.materialism_independent
#check OIT.Extension.bm_iff_cm_with_coverage
#check OIT.Extension.bm_not_implies_mat
#check OIT.Extension.bm_does_not_force_source
#check OIT.Extension.isolated_not_bm
#check OIT.Extension.rooted_basis
#check OIT.Extension.rooted_zero_underived
#check OIT.Extension.rooted_has_regress
#check OIT.Extension.cm_not_implies_bm_even_with_source
#check OIT.Extension.material_source_coverage_allows_regress
#check OIT.Extension.causal_closure_allows_nonmaterial_ground
#check OIT.Extension.psr_nonmaterial_source
#check OIT.Extension.psr_materialism_incompatible
#check OIT.Extension.psr_material_noncontingent_source
#check OIT.Extension.opposition_as_dependence_incompatible
#check OIT.Extension.terminal_absolute_incompatible
#check OIT.Extension.universal_production_no_source
#check OIT.Extension.absolute_ground_result_incompatible
#check OIT.DyadicV4.adj_irrefl
#check OIT.DyadicV4.adj_no_chain
#check OIT.DyadicV4.encoded_basis
#check OIT.DyadicV4.encoded_coverage
#check OIT.DyadicV4.vertex_domain
#check OIT.DyadicV4.decode_iff
#check OIT.DyadicV4.eval_iff
#check OIT.DyadicV4.encoded_eval_iff
#check OIT.DyadicV4.semantic_equisatisfiability


-- Final dependency audit for every public target.
#print axioms OIT.lemma1_omega
#print axioms OIT.lemma1_phi
#print axioms OIT.bridge_omega_implies_bridge_p
#print axioms OIT.section45_counterexample
#print axioms OIT.corrected_criterion
#print axioms OIT.Extension.materialism_independent
#print axioms OIT.Extension.bm_iff_cm_with_coverage
#print axioms OIT.Extension.bm_not_implies_mat
#print axioms OIT.Extension.bm_does_not_force_source
#print axioms OIT.Extension.isolated_not_bm
#print axioms OIT.Extension.rooted_basis
#print axioms OIT.Extension.rooted_zero_underived
#print axioms OIT.Extension.rooted_has_regress
#print axioms OIT.Extension.cm_not_implies_bm_even_with_source
#print axioms OIT.Extension.material_source_coverage_allows_regress
#print axioms OIT.Extension.causal_closure_allows_nonmaterial_ground
#print axioms OIT.Extension.psr_nonmaterial_source
#print axioms OIT.Extension.psr_materialism_incompatible
#print axioms OIT.Extension.psr_material_noncontingent_source
#print axioms OIT.Extension.opposition_as_dependence_incompatible
#print axioms OIT.Extension.terminal_absolute_incompatible
#print axioms OIT.Extension.universal_production_no_source
#print axioms OIT.Extension.absolute_ground_result_incompatible
#print axioms OIT.DyadicV4.adj_irrefl
#print axioms OIT.DyadicV4.adj_no_chain
#print axioms OIT.DyadicV4.encoded_basis
#print axioms OIT.DyadicV4.encoded_coverage
#print axioms OIT.DyadicV4.vertex_domain
#print axioms OIT.DyadicV4.decode_iff
#print axioms OIT.DyadicV4.eval_iff
#print axioms OIT.DyadicV4.encoded_eval_iff
#print axioms OIT.DyadicV4.semantic_equisatisfiability


/-! OIT V6: explicit first-order syntax reduction.
Historical extension of V5, integrated into this single-file artifact.
No new axioms or admitted proofs; included in the reported V14 audit.
The target is the SAME Formula syntax (one binary relation and equality).
Satisfiability is at an assignment; existential closure yields sentences.
Unconditional undecidability is proved in V14 using V11 and later modules. -/
namespace OIT
namespace V6
open DyadicV4

-- Classical derived connectives, expanded into bot, imp, all.
def neg (f : Formula) : Formula := .imp f .bot
def conj (f g : Formula) : Formula := neg (.imp f (neg g))
def ex (f : Formula) : Formula := neg (.all (neg f))

theorem eval_conj {X : Type} (G : X → X → Prop) (ρ : Nat → X)
    (f g : Formula) :
    Eval G ρ (conj f g) ↔ Eval G ρ f ∧ Eval G ρ g := by
  classical
  change ¬ (Eval G ρ f → ¬ Eval G ρ g) ↔ _
  tauto

theorem eval_ex {X : Type} (G : X → X → Prop) (ρ : Nat → X)
    (f : Formula) :
    Eval G ρ (ex f) ↔ ∃ x, Eval G (push x ρ) f := by
  classical
  change (¬ ∀ x, ¬ Eval G (push x ρ) f) ↔ _
  constructor
  · intro h
    by_contra hn
    apply h
    intro x hx
    exact hn ⟨x, hx⟩
  · rintro ⟨x, hx⟩ h
    exact h x hx

-- New binders e,p,q have indices 2,1,0, respectively.
-- Every preexisting variable is shifted by three, including the tags.
def atom (b s t i j : Nat) : Formula :=
  ex (ex (ex (conj (.rel 2 (b+3))
    (conj (.rel (i+3) 1)
    (conj (.rel 2 1)
    (conj (.rel (s+3) 1)
    (conj (.rel (j+3) 0)
    (conj (.rel 2 0) (.rel (t+3) 0)))))))))

theorem eval_atom {X : Type} (G : X → X → Prop) (ρ : Nat → X)
    (b s t i j : Nat) :
    Eval G ρ (atom b s t i j) ↔ decode G (ρ b) (ρ s) (ρ t) (ρ i) (ρ j) := by
  simp only [atom, eval_ex, eval_conj, Eval] <;> rfl

def liftIndex (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => r n + 1

-- Computed syntax, not a semantic oracle.
def translate : Formula → Nat → Nat → Nat → Nat → (Nat → Nat) → Formula
  | .rel i j, _, b, s, t, r => atom b s t (r i) (r j)
  | .equal i j, _, _, _, _, r => .equal (r i) (r j)
  | .bot, _, _, _, _, _ => .bot
  | .imp f g, a, b, s, t, r =>
      .imp (translate f a b s t r) (translate g a b s t r)
  | .all f, a, b, s, t, r =>
      .all (.imp (.rel 0 (a+1))
        (translate f (a+1) (b+1) (s+1) (t+1) (liftIndex r)))

theorem translation_correct {X : Type} (G : X → X → Prop) (f : Formula) :
    ∀ (a b s t : Nat) (r : Nat → Nat) (ρ : Nat → X),
      Eval G ρ (translate f a b s t r) ↔
      EvalOn (fun v => G v (ρ a)) (decode G (ρ b) (ρ s) (ρ t))
        (fun n => ρ (r n)) f := by
  induction f with
  | rel i j =>
    intro a b s t r ρ
    exact eval_atom G ρ b s t (r i) (r j)
  | equal i j => intro a b s t r ρ; rfl
  | bot => intro a b s t r ρ; rfl
  | imp f g ihf ihg =>
    intro a b s t r ρ
    change (Eval G ρ (translate f a b s t r) →
      Eval G ρ (translate g a b s t r)) ↔
      (EvalOn _ _ _ f → EvalOn _ _ _ g)
    rw [ihf a b s t r ρ, ihg a b s t r ρ]
  | all f ih =>
    intro a b s t r ρ
    change (∀ y, G y (ρ a) → Eval G (push y ρ)
      (translate f (a+1) (b+1) (s+1) (t+1) (liftIndex r))) ↔
      (∀ y, G y (ρ a) → EvalOn (fun v => G v (ρ a))
        (decode G (ρ b) (ρ s) (ρ t)) (push y (fun n => ρ (r n))) f)
    have step (y : X) :
        Eval G (push y ρ) (translate f (a+1) (b+1) (s+1) (t+1) (liftIndex r)) ↔
        EvalOn (fun v => G v (ρ a)) (decode G (ρ b) (ρ s) (ρ t))
          (push y (fun n => ρ (r n))) f := by
      have he : (fun n => push y ρ (liftIndex r n)) =
          push y (fun n => ρ (r n)) := by
        funext n
        cases n <;> rfl
      have h := ih (a+1) (b+1) (s+1) (t+1) (liftIndex r) (push y ρ)
      rw [he] at h
      exact h
    exact ⟨fun h y hy => (step y).mp (h y hy),
      fun h y hy => (step y).mpr (h y hy)⟩

-- A computable overestimate of the free-variable bound.
-- Not subtracting at a quantifier is harmless and simplifies the proof.
def bound : Formula → Nat
  | .rel i j => max i j + 1
  | .equal i j => max i j + 1
  | .bot => 0
  | .imp f g => max (bound f) (bound g)
  | .all f => bound f

theorem evalOn_agree {X : Type} (V : X → Prop) (H : X → X → Prop)
    (f : Formula) : ∀ (ρ σ : Nat → X),
      (∀ i, i < bound f → ρ i = σ i) →
      (EvalOn V H ρ f ↔ EvalOn V H σ f) := by
  induction f with
  | rel i j =>
    intro ρ σ h
    have hi : i < bound (.rel i j) := by
      change i < max i j + 1
      exact Nat.lt_succ_of_le (le_max_left _ _)
    have hj : j < bound (.rel i j) := by
      change j < max i j + 1
      exact Nat.lt_succ_of_le (le_max_right _ _)
    change H (ρ i) (ρ j) ↔ H (σ i) (σ j)
    rw [h i hi, h j hj]
  | equal i j =>
    intro ρ σ h
    have hi : i < bound (.equal i j) := by
      change i < max i j + 1
      exact Nat.lt_succ_of_le (le_max_left _ _)
    have hj : j < bound (.equal i j) := by
      change j < max i j + 1
      exact Nat.lt_succ_of_le (le_max_right _ _)
    change (ρ i = ρ j) ↔ (σ i = σ j)
    rw [h i hi, h j hj]
  | bot => intro ρ σ h; rfl
  | imp f g ihf ihg =>
    intro ρ σ h
    have hf : ∀ i, i < bound f → ρ i = σ i := by
      intro i hi
      apply h
      exact lt_of_lt_of_le hi (le_max_left _ _)
    have hg : ∀ i, i < bound g → ρ i = σ i := by
      intro i hi
      apply h
      exact lt_of_lt_of_le hi (le_max_right _ _)
    change (EvalOn V H ρ f → EvalOn V H ρ g) ↔
      (EvalOn V H σ f → EvalOn V H σ g)
    rw [ihf ρ σ hf, ihg ρ σ hg]
  | all f ih =>
    intro ρ σ h
    have hp (y : X) : ∀ i, i < bound f → push y ρ i = push y σ i := by
      intro i hi
      cases i with
      | zero => rfl
      | succ n =>
        change ρ n = σ n
        apply h
        change n < bound f
        omega
    change (∀ y, V y → EvalOn V H (push y ρ) f) ↔
      (∀ y, V y → EvalOn V H (push y σ) f)
    exact ⟨fun h₁ y hy => (ih _ _ (hp y)).mp (h₁ y hy),
      fun h₂ y hy => (ih _ _ (hp y)).mpr (h₂ y hy)⟩

-- Finite guard: all relevant free variables are in the decoded domain.
def guard (a : Nat) : Nat → Formula
  | 0 => .imp .bot .bot
  | n+1 => conj (.rel (n+4) a) (guard a n)

theorem guard_correct {X : Type} (G : X → X → Prop) (ρ : Nat → X)
    (a n : Nat) : Eval G ρ (guard a n) ↔
      ∀ i, i < n → G (ρ (i+4)) (ρ a) := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi
      exact (Nat.not_lt_zero i hi).elim
    · intro _ h
      exact h
  | succ n ih =>
    change Eval G ρ (conj (.rel (n+4) a) (guard a n)) ↔ _
    rw [eval_conj, ih]
    change (G (ρ (n+4)) (ρ a) ∧ ∀ i, i < n → G (ρ (i+4)) (ρ a)) ↔ _
    constructor
    · rintro ⟨hn, hprev⟩ i hi
      by_cases he : i = n
      · subst i; exact hn
      · exact hprev i (by omega)
    · intro h
      exact ⟨h n (by omega), fun i hi => h i (by omega)⟩

-- Free indices 0,1,2,3 are tags a,b,s,t; source variables start at 4.
-- The existential guard ensures a nonempty decoded graph, even for bot-free
-- sentences that have no free variables.
def reduce (f : Formula) : Formula :=
  conj (ex (.rel 0 1))
    (conj (guard 0 (bound f)) (translate f 0 1 2 3 (fun n => n+4)))

def OITSat (f : Formula) : Prop :=
  ∃ (m : Model) (ρ : Nat → m.D),
    Basis m ∧ BridgeOmega m ∧ Eval m.R ρ f

theorem reduce_correct (f : Formula) : ModelSat f ↔ OITSat (reduce f) := by
  constructor
  · rintro ⟨m, a, b, s, t, σ, hb, hc, hσ, hf⟩
    let ρ := push a (push b (push s (push t σ)))
    refine ⟨m, ρ, hb, hc, ?_⟩
    unfold reduce
    apply (eval_conj _ _ _ _).mpr
    constructor
    · apply (eval_ex _ _ _).mpr
      exact ⟨σ 0, hσ 0⟩
    · apply (eval_conj _ _ _ _).mpr
      constructor
      · apply (guard_correct m.R ρ 0 (bound f)).mpr
        intro i hi
        exact hσ i
      · apply (translation_correct m.R f 0 1 2 3 (fun n => n+4) ρ).mpr
        exact hf
  · rintro ⟨m, ρ, hb, hc, hf⟩
    unfold reduce at hf
    obtain ⟨hn, hrest⟩ := (eval_conj _ _ _ _).mp hf
    obtain ⟨v, hv⟩ := (eval_ex _ _ _).mp hn
    change m.R v (ρ 0) at hv
    obtain ⟨hg, ht⟩ := (eval_conj _ _ _ _).mp hrest
    have hg' := (guard_correct m.R ρ 0 (bound f)).mp hg
    have ht' := (translation_correct m.R f 0 1 2 3 (fun n => n+4) ρ).mp ht
    let σ : Nat → m.D := fun i => if i < bound f then ρ (i+4) else v
    have hσ : ∀ i, m.R (σ i) (ρ 0) := by
      intro i
      by_cases hi : i < bound f
      · simpa [σ, hi] using hg' i hi
      · simpa [σ, hi] using hv
    refine ⟨m, ρ 0, ρ 1, ρ 2, ρ 3, σ, hb, hc, hσ, ?_⟩
    apply (evalOn_agree (fun z => m.R z (ρ 0))
      (decode m.R (ρ 1) (ρ 2) (ρ 3)) f (fun i => ρ (i+4)) σ ?_).mp ht'
    intro i hi
    simp [σ, hi]

-- The actual many-one reduction equivalence, composed with verified V5.
theorem syntax_equisatisfiability (f : Formula) :
    GraphSat f ↔ OITSat (reduce f) :=
  (semantic_equisatisfiability f).trans (reduce_correct f)

end V6
end OIT

#check OIT.V6.translate
#check OIT.V6.reduce
#check OIT.V6.translation_correct
#check OIT.V6.reduce_correct
#check OIT.V6.syntax_equisatisfiability
#print axioms OIT.V6.eval_atom
#print axioms OIT.V6.translation_correct
#print axioms OIT.V6.evalOn_agree
#print axioms OIT.V6.guard_correct
#print axioms OIT.V6.reduce_correct
#print axioms OIT.V6.syntax_equisatisfiability

/-! OIT V7: conditional transfer of algorithmic undecidability.

Preserves V6. Uses Mathlib's actual computability predicates, rather than
classical Decidable or arbitrary Boolean-valued functions.

Scope: formulas in the single-binary-relation/equality language, interpreted
in models satisfying Basis and BridgeOmega, at arbitrary assignments.
The V7 transfer has hypotheses: a Primcodable instance, computability of
V6.reduce, and source undecidability. V8 and V9 supply the first two;
V11 through V14 discharge source undecidability, with no new axioms.
Hostert, Dudenhefner and Kirst (ITP 2022) is related prior work.
Independent reproduction of the complete V14 build remains outstanding.
-/
namespace OIT
namespace V7
open DyadicV4

-- Semantic consequence of the fixed background theory.
def OITValid (f : Formula) : Prop :=
  ∀ (m : Model) (ρ : Nat → m.D),
    Basis m → BridgeOmega m → Eval m.R ρ f

-- A model of the negation is a countermodel to consequence.
theorem sat_neg_iff_not_valid (f : Formula) :
    V6.OITSat (V6.neg f) ↔ ¬ OITValid f := by
  classical
  constructor
  · rintro ⟨m, ρ, hb, hc, hn⟩ hv
    change (Eval m.R ρ f → False) at hn
    exact hn (hv m ρ hb hc)
  · intro h
    by_contra hn
    apply h
    intro m ρ hb hc
    by_contra hf
    apply hn
    exact ⟨m, ρ, hb, hc, hf⟩

-- The dual direction: unsatisfiability is validity of a negation.
theorem valid_neg_iff_not_sat (f : Formula) :
    OITValid (V6.neg f) ↔ ¬ V6.OITSat f := by
  constructor
  · rintro hv ⟨m, ρ, hb, hc, hf⟩
    exact (hv m ρ hb hc) hf
  · intro hn m ρ hb hc hf
    exact hn ⟨m, ρ, hb, hc, hf⟩

-- Source SAT reduces to failure of consequence in the fixed OIT class.
theorem source_sat_iff_not_consequence (f : Formula) :
    GraphSat f ↔ ¬ OITValid (V6.neg (V6.reduce f)) := by
  classical
  rw [valid_neg_iff_not_sat, not_not]
  exact V6.syntax_equisatisfiability f

section Computability

-- An explicit coding assumption, not an arbitrary choice of a Decidable instance.
variable [Primcodable Formula]

-- Mathlib computable many-one reduction (not merely a semantic equivalence).
theorem graph_many_one_oit (hr : Computable V6.reduce) :
    ManyOneReducible GraphSat V6.OITSat := by
  exact ⟨V6.reduce, hr, V6.syntax_equisatisfiability⟩

-- Conditional computability transfer. No source undecidability is assumed here.
theorem graph_computable_of_oit (hr : Computable V6.reduce)
    (ht : ComputablePred V6.OITSat) : ComputablePred GraphSat := by
  exact ComputablePred.computable_of_manyOneReducible (graph_many_one_oit hr) ht

-- The source undecidability theorem must be established for this coding.
theorem oit_sat_undecidable (hr : Computable V6.reduce)
    (hs : ¬ ComputablePred GraphSat) : ¬ ComputablePred V6.OITSat := by
  intro ht
  exact hs (graph_computable_of_oit hr ht)

-- From a computable consequence test one obtains a computable SAT test.
theorem oit_sat_computable_of_consequence (hn : Computable V6.neg)
    (hv : ComputablePred OITValid) : ComputablePred V6.OITSat := by
  have hred : ManyOneReducible V6.OITSat (fun f => ¬ OITValid f) := by
    refine ⟨V6.neg, hn, ?_⟩
    intro f
    classical
    change V6.OITSat f ↔ ¬ OITValid (V6.neg f)
    constructor
    · intro hs hv'
      exact (valid_neg_iff_not_sat f).mp hv' hs
    · intro h
      by_contra hs
      exact h ((valid_neg_iff_not_sat f).mpr hs)
  exact ComputablePred.computable_of_manyOneReducible hred hv.not

-- The second conditional transfer: consequence over the fixed OIT background.
theorem oit_consequence_undecidable (hr : Computable V6.reduce)
    (hn : Computable V6.neg) (hs : ¬ ComputablePred GraphSat) :
    ¬ ComputablePred OITValid := by
  intro hv
  exact oit_sat_undecidable hr hs (oit_sat_computable_of_consequence hn hv)

end Computability
end V7
end OIT

#check OIT.V7.OITValid
#check OIT.V7.sat_neg_iff_not_valid
#check OIT.V7.valid_neg_iff_not_sat
#check OIT.V7.source_sat_iff_not_consequence
#check OIT.V7.graph_many_one_oit
#check OIT.V7.graph_computable_of_oit
#check OIT.V7.oit_sat_undecidable
#check OIT.V7.oit_sat_computable_of_consequence
#check OIT.V7.oit_consequence_undecidable
#print axioms OIT.V6.reduce
#print axioms OIT.V6.neg
#print axioms OIT.V7.sat_neg_iff_not_valid
#print axioms OIT.V7.valid_neg_iff_not_sat
#print axioms OIT.V7.source_sat_iff_not_consequence
#print axioms OIT.V7.graph_many_one_oit
#print axioms OIT.V7.graph_computable_of_oit
#print axioms OIT.V7.oit_sat_undecidable
#print axioms OIT.V7.oit_sat_computable_of_consequence
#print axioms OIT.V7.oit_consequence_undecidable

/-! OIT V8: concrete coding of the syntax and primitive-recursive operations.
Historical coding extension; independent reproduction remains outstanding.
The Mathlib partial-recursive Code type is used ONLY as a finite tree datatype.
No semantics of programs are used to encode the truth of formulas.
V9 supplies full computability of reduce; V14 supplies source undecidability.
This module retains the earlier conditional transfer.
-/
namespace OIT
namespace V8
open DyadicV4
abbrev Tree := Nat.Partrec.Code

-- Unary natural-number codes use the existing Code.const constructor.
def index : Tree → Nat
  | .comp _ c => index c + 1
  | _ => 0

theorem index_const (n : Nat) : index (Nat.Partrec.Code.const n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => change index (Nat.Partrec.Code.const n) + 1 = n + 1; rw [ih]

-- The five formula constructors have distinct outer tags.
def pack : Formula → Tree
  | .rel i j => .prec (Nat.Partrec.Code.const i) (Nat.Partrec.Code.const j)
  | .equal i j => .comp (Nat.Partrec.Code.const i) (Nat.Partrec.Code.const j)
  | .bot => .zero
  | .imp f g => .pair (pack f) (pack g)
  | .all f => .rfind' (pack f)

-- Total decoder: noncanonical codes have an explicitly specified meaning.
def unpack : Tree → Formula
  | .prec c d => .rel (index c) (index d)
  | .comp c d => .equal (index c) (index d)
  | .pair c d => .imp (unpack c) (unpack d)
  | .rfind' c => .all (unpack c)
  | _ => .bot

theorem unpack_pack (f : Formula) : unpack (pack f) = f := by
  induction f <;> simp [pack, unpack, index_const, *]

-- A fold on formulas, with ordinary first-order syntactic constructors.
def foldFormula {σ : Type} (r e : Nat × Nat → σ) (z : σ)
    (i : σ × σ → σ) (q : σ → σ) : Formula → σ
  | .rel a b => r (a,b)
  | .equal a b => e (a,b)
  | .bot => z
  | .imp f g => i (foldFormula r e z i q f, foldFormula r e z i q g)
  | .all f => q (foldFormula r e z i q f)

-- The same fold on trees computes the index and folded formula together.
def foldTree {σ : Type} (r e : Nat × Nat → σ) (z : σ)
    (i : σ × σ → σ) (q : σ → σ) (c : Tree) : Nat × σ :=
  Nat.Partrec.Code.recOn c (0,z) (0,z) (0,z) (0,z)
    (fun _ _ x y => (0, i (x.2,y.2)))
    (fun _ _ x y => (y.1+1, e (x.1,y.1)))
    (fun _ _ x y => (0, r (x.1,y.1)))
    (fun _ x => (0, q x.2))

theorem foldTree_correct {σ : Type} (r e : Nat × Nat → σ) (z : σ)
    (i : σ × σ → σ) (q : σ → σ) (c : Tree) :
    foldTree r e z i q c = (index c, foldFormula r e z i q (unpack c)) := by
  induction c with
  | zero => rfl
  | succ => rfl
  | left => rfl
  | right => rfl
  | pair c d hc hd =>
    change (0, i ((foldTree r e z i q c).2,(foldTree r e z i q d).2)) = _
    rw [hc,hd] <;> rfl
  | comp c d hc hd =>
    change ((foldTree r e z i q d).1+1, e ((foldTree r e z i q c).1,(foldTree r e z i q d).1)) = _
    rw [hc,hd] <;> rfl
  | prec c d hc hd =>
    change (0, r ((foldTree r e z i q c).1,(foldTree r e z i q d).1)) = _
    rw [hc,hd] <;> rfl
  | rfind' c hc =>
    change (0, q (foldTree r e z i q c).2) = _
    rw [hc] <;> rfl

-- Primitive recursion on the existing Mathlib tree type.
theorem prim_foldTree {α σ : Type} [Primcodable α] [Primcodable σ]
    (c : α → Tree) (r e : α → Nat × Nat → σ) (z : α → σ)
    (i : α → σ × σ → σ) (q : α → σ → σ)
    (hc : Primrec c) (hr : Primrec₂ r) (he : Primrec₂ e)
    (hz : Primrec z) (hi : Primrec₂ i) (hq : Primrec₂ q) :
    Primrec (fun a => foldTree (r a) (e a) (z a) (i a) (q a) (c a)) := by
  unfold foldTree
  apply Nat.Partrec.Code.primrec_recOn (c := c) hc
  · exact (Primrec.const 0).pair hz
  · exact (Primrec.const 0).pair hz
  · exact (Primrec.const 0).pair hz
  · exact (Primrec.const 0).pair hz
  · let A := α × Tree × Tree × (Nat × σ) × (Nat × σ)
    have hL : Primrec (fun p : A => p.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hR : Primrec (fun p : A => p.2.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    exact (Primrec.const 0).pair
      (hi.comp Primrec.fst ((Primrec.snd.comp hL).pair (Primrec.snd.comp hR)))
  · let A := α × Tree × Tree × (Nat × σ) × (Nat × σ)
    have hL : Primrec (fun p : A => p.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hR : Primrec (fun p : A => p.2.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    exact (Primrec.succ.comp (Primrec.fst.comp hR)).pair
      (he.comp Primrec.fst ((Primrec.fst.comp hL).pair (Primrec.fst.comp hR)))
  · let A := α × Tree × Tree × (Nat × σ) × (Nat × σ)
    have hL : Primrec (fun p : A => p.2.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    have hR : Primrec (fun p : A => p.2.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
    exact (Primrec.const 0).pair
      (hr.comp Primrec.fst ((Primrec.fst.comp hL).pair (Primrec.fst.comp hR)))
  · exact (Primrec.const 0).pair
      (hq.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

-- Tree-level formula constructors are primitive recursive.
def treeRel (p : Nat × Nat) : Tree := .prec (Nat.Partrec.Code.const p.1) (Nat.Partrec.Code.const p.2)
def treeEq (p : Nat × Nat) : Tree := .comp (Nat.Partrec.Code.const p.1) (Nat.Partrec.Code.const p.2)
def treeImp (p : Tree × Tree) : Tree := .pair p.1 p.2

theorem prim_treeRel : Primrec treeRel :=
  Nat.Partrec.Code.primrec₂_prec.comp
    (Nat.Partrec.Code.primrec_const.comp Primrec.fst)
    (Nat.Partrec.Code.primrec_const.comp Primrec.snd)

theorem prim_treeEq : Primrec treeEq :=
  Nat.Partrec.Code.primrec₂_comp.comp
    (Nat.Partrec.Code.primrec_const.comp Primrec.fst)
    (Nat.Partrec.Code.primrec_const.comp Primrec.snd)

theorem prim_treeImp : Primrec treeImp :=
  Nat.Partrec.Code.primrec₂_pair.comp Primrec.fst Primrec.snd

theorem foldFormula_pack (f : Formula) :
    foldFormula treeRel treeEq (.zero : Tree) treeImp Nat.Partrec.Code.rfind' f = pack f := by
  induction f <;> simp [foldFormula, treeRel, treeEq, treeImp, pack, *]

def normalTree (c : Tree) : Tree :=
  (foldTree treeRel treeEq (.zero : Tree) treeImp Nat.Partrec.Code.rfind' c).2

theorem normalTree_eq (c : Tree) : normalTree c = pack (unpack c) := by
  unfold normalTree
  rw [foldTree_correct]
  exact foldFormula_pack (unpack c)

theorem prim_normalTree : Primrec normalTree := by
  unfold normalTree
  apply Primrec.snd.comp
  exact prim_foldTree (fun c : Tree => c)
    (fun _ => treeRel) (fun _ => treeEq) (fun _ => Nat.Partrec.Code.zero)
    (fun _ => treeImp) (fun _ => Nat.Partrec.Code.rfind')
    Primrec.id (prim_treeRel.comp₂ Primrec₂.right)
    (prim_treeEq.comp₂ Primrec₂.right) (Primrec.const _)
    (prim_treeImp.comp₂ Primrec₂.right)
    (Nat.Partrec.Code.primrec_rfind'.comp₂ Primrec₂.right)

-- Concrete numerical encoding. A decoder is defined for every natural.
def formulaEncodable : Encodable Formula where
  encode f := Encodable.encode (pack f)
  decode n := some (unpack (Denumerable.ofNat Tree n))
  encodek f := by simp [unpack_pack]

-- The Primcodable axiom is discharged using the computable normalizer.
instance formulaPrimcodable : Primcodable Formula where
  toEncodable := formulaEncodable
  prim := by
    have hp : Primrec (fun n : Nat =>
        Nat.succ (Encodable.encode (normalTree (Denumerable.ofNat Tree n)))) :=
      Primrec.succ.comp (Primrec.encode.comp (prim_normalTree.comp (Primrec.ofNat Tree)))
    apply (Primrec.nat_iff.mp hp).of_eq
    intro n
    change Nat.succ (Encodable.encode (normalTree (Denumerable.ofNat Tree n))) =
      Nat.succ (Encodable.encode (pack (unpack (Denumerable.ofNat Tree n))))
    rw [normalTree_eq]

theorem prim_pack : Primrec pack := by
  have h : Primrec (fun f : Formula => Denumerable.ofNat Tree (Encodable.encode f)) :=
    (Primrec.ofNat Tree).comp Primrec.encode
  apply h.of_eq
  intro f
  change Denumerable.ofNat Tree (Encodable.encode (pack f)) = pack f
  exact Denumerable.ofNat_encode _

theorem prim_unpack : Primrec unpack := by
  apply Primrec.encode_iff.mp
  have h : Primrec (fun c : Tree => Encodable.encode (normalTree c)) :=
    Primrec.encode.comp prim_normalTree
  apply h.of_eq
  intro c
  change Encodable.encode (normalTree c) = Encodable.encode (pack (unpack c))
  rw [normalTree_eq]

-- General recursion on the actual Formula type is primitive recursive.
theorem prim_foldFormula {α σ : Type} [Primcodable α] [Primcodable σ]
    (f : α → Formula) (r e : α → Nat × Nat → σ) (z : α → σ)
    (i : α → σ × σ → σ) (q : α → σ → σ)
    (hf : Primrec f) (hr : Primrec₂ r) (he : Primrec₂ e)
    (hz : Primrec z) (hi : Primrec₂ i) (hq : Primrec₂ q) :
    Primrec (fun a => foldFormula (r a) (e a) (z a) (i a) (q a) (f a)) := by
  have h := Primrec.snd.comp (prim_foldTree (fun a => pack (f a)) r e z i q
    (prim_pack.comp hf) hr he hz hi hq)
  apply h.of_eq
  intro a
  rw [foldTree_correct, unpack_pack]

-- Primitive-recursive constructors, now in the concrete Formula coding.
theorem prim_rel : Primrec₂ Formula.rel := by
  exact (prim_unpack.comp₂
    (Nat.Partrec.Code.primrec₂_prec.comp₂
      (Nat.Partrec.Code.primrec_const.comp₂ Primrec₂.left)
      (Nat.Partrec.Code.primrec_const.comp₂ Primrec₂.right))).of_eq
    (fun a b => by simp [unpack, index_const])

theorem prim_equal : Primrec₂ Formula.equal := by
  exact (prim_unpack.comp₂
    (Nat.Partrec.Code.primrec₂_comp.comp₂
      (Nat.Partrec.Code.primrec_const.comp₂ Primrec₂.left)
      (Nat.Partrec.Code.primrec_const.comp₂ Primrec₂.right))).of_eq
    (fun a b => by simp [unpack, index_const])

theorem prim_imp : Primrec₂ Formula.imp := by
  exact (prim_unpack.comp₂
    (Nat.Partrec.Code.primrec₂_pair.comp₂
      (prim_pack.comp₂ Primrec₂.left) (prim_pack.comp₂ Primrec₂.right))).of_eq
    (fun f g => by simp [unpack, unpack_pack])

theorem prim_all : Primrec Formula.all := by
  exact (prim_unpack.comp (Nat.Partrec.Code.primrec_rfind'.comp prim_pack)).of_eq
    (fun f => by simp [unpack, unpack_pack])

theorem prim_neg : Primrec V6.neg :=
  prim_imp.comp Primrec.id (Primrec.const Formula.bot)

theorem computable_neg : Computable V6.neg := prim_neg.to_comp

theorem prim_conj : Primrec₂ V6.conj :=
  prim_neg.comp₂ (prim_imp.comp₂ Primrec₂.left (prim_neg.comp₂ Primrec₂.right))

theorem prim_ex : Primrec V6.ex := prim_neg.comp (prim_all.comp prim_neg)

-- Bound and guard are the non-translation parts of the V6 reduction.
theorem prim_bound : Primrec V6.bound := by
  let r : Nat × Nat → Nat := fun p => max p.1 p.2 + 1
  have hr : Primrec r := Primrec.succ.comp (Primrec.nat_max.comp Primrec.fst Primrec.snd)
  have h := prim_foldFormula (fun f : Formula => f)
    (fun _ => r) (fun _ => r) (fun _ => (0 : Nat))
    (fun _ p => max p.1 p.2) (fun _ n => n)
    Primrec.id (hr.comp₂ Primrec₂.right) (hr.comp₂ Primrec₂.right)
    (Primrec.const _) ((Primrec.nat_max.comp Primrec.fst Primrec.snd).comp₂ Primrec₂.right)
    Primrec₂.right
  apply h.of_eq
  intro f
  induction f <;> simp [foldFormula, V6.bound, r, *]

theorem prim_guard_zero : Primrec (V6.guard 0) := by
  have hstep : Primrec₂ (fun n (f : Formula) => V6.conj (.rel (n+4) 0) f) :=
    prim_conj.comp₂
      (prim_rel.comp₂ (Primrec.nat_add.comp₂ Primrec₂.left (Primrec₂.const 4)) (Primrec₂.const 0))
      Primrec₂.right
  have h := Primrec.nat_rec₁ (.imp .bot .bot : Formula) hstep
  apply h.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change V6.conj (.rel (n+4) 0) (Nat.rec (.imp .bot .bot) (fun k f => V6.conj (.rel (k+4) 0) f) n) = _
    rw [ih] <;> rfl

-- In V8, full translation computability and source undecidability are
-- hypotheses; they are discharged in V9 and V14, respectively.
theorem oit_sat_undecidable_coded (hr : Computable V6.reduce)
    (hs : ¬ ComputablePred GraphSat) : ¬ ComputablePred V6.OITSat :=
  V7.oit_sat_undecidable hr hs

theorem oit_consequence_undecidable_coded (hr : Computable V6.reduce)
    (hs : ¬ ComputablePred GraphSat) : ¬ ComputablePred V7.OITValid :=
  V7.oit_consequence_undecidable hr computable_neg hs

end V8
end OIT

#synth Primcodable OIT.DyadicV4.Formula
#check OIT.V8.oit_consequence_undecidable_coded
#print axioms OIT.V8.unpack_pack
#print axioms OIT.V8.foldTree_correct
#print axioms OIT.V8.prim_foldTree
#print axioms OIT.V8.formulaPrimcodable
#print axioms OIT.V8.prim_pack
#print axioms OIT.V8.prim_unpack
#print axioms OIT.V8.prim_foldFormula
#print axioms OIT.V8.prim_rel
#print axioms OIT.V8.prim_equal
#print axioms OIT.V8.prim_imp
#print axioms OIT.V8.prim_all
#print axioms OIT.V8.computable_neg
#print axioms OIT.V8.prim_bound
#print axioms OIT.V8.prim_guard_zero
#print axioms OIT.V8.oit_sat_undecidable_coded
#print axioms OIT.V8.oit_consequence_undecidable_coded


/-! OIT V9: primitive-recursive full reduction (historical module).
A finite table stores translations at every binder depth below a fixed limit.
Its entries agree with the original V6 translator wherever sufficient depth
remains. V14 discharges the source undecidability hypothesis.
-/
namespace OIT
namespace V9
open DyadicV4 V8

-- Bound variables remain unchanged; free variables move past the four tags.
def rename (d n : Nat) : Nat := if n < d then n else n + 4

theorem lift_rename (d : Nat) : V6.liftIndex (rename d) = rename (d+1) := by
  funext n
  cases n with
  | zero => simp [V6.liftIndex, rename]
  | succ n =>
    by_cases h : n < d
    · have h' : n+1 < d+1 := by omega
      simp [V6.liftIndex, rename, h, h']
    · have h' : ¬ n+1 < d+1 := by omega
      simp [V6.liftIndex, rename, h, h'] <;> omega

theorem prim_rename : Primrec₂ rename := by
  change Primrec (fun p : Nat × Nat => if p.2 < p.1 then p.2 else p.2+4)
  exact Primrec.ite (Primrec.nat_lt.comp Primrec.snd Primrec.fst)
    Primrec.snd (Primrec.nat_add.comp Primrec.snd (Primrec.const 4))

def height : Formula → Nat
  | .rel _ _ => 0
  | .equal _ _ => 0
  | .bot => 0
  | .imp f g => max (height f) (height g)
  | .all f => height f + 1

theorem prim_height : Primrec height := by
  have h := prim_foldFormula (fun f : Formula => f)
    (fun _ _ => (0 : Nat)) (fun _ _ => (0 : Nat)) (fun _ => (0 : Nat))
    (fun _ p => max p.1 p.2) (fun _ n => n+1)
    Primrec.id (Primrec₂.const 0) (Primrec₂.const 0) (Primrec.const 0)
    ((Primrec.nat_max.comp Primrec.fst Primrec.snd).comp₂ Primrec₂.right)
    (Primrec.succ.comp₂ Primrec₂.right)
  apply h.of_eq
  intro f
  induction f <;> simp [foldFormula, height, *]

-- Specialized atom constructors at an arbitrary binder depth.
def relAt (p : Nat × Nat) (d : Nat) : Formula :=
  V6.atom (d+1) (d+2) (d+3) (rename d p.1) (rename d p.2)

def eqAt (p : Nat × Nat) (d : Nat) : Formula :=
  .equal (rename d p.1) (rename d p.2)

theorem prim_relAt : Primrec₂ relAt := by
  let A := (Nat × Nat) × Nat
  have hd : Primrec (fun p : A => p.2) := Primrec.snd
  have hi : Primrec (fun p : A => rename p.2 p.1.1) :=
    prim_rename.comp hd (Primrec.fst.comp Primrec.fst)
  have hj : Primrec (fun p : A => rename p.2 p.1.2) :=
    prim_rename.comp hd (Primrec.snd.comp Primrec.fst)
  have addC (c : Nat) {f : A → Nat} (hf : Primrec f) :
      Primrec (fun p => f p + c) := Primrec.nat_add.comp hf (Primrec.const c)
  change Primrec (fun p : A => relAt p.1 p.2)
  unfold relAt V6.atom
  exact prim_ex.comp (prim_ex.comp (prim_ex.comp
    (prim_conj.comp (prim_rel.comp (Primrec.const 2) (addC 3 (addC 1 hd)))
    (prim_conj.comp (prim_rel.comp (addC 3 hi) (Primrec.const 1))
    (prim_conj.comp (prim_rel.comp (Primrec.const 2) (Primrec.const 1))
    (prim_conj.comp (prim_rel.comp (addC 3 (addC 2 hd)) (Primrec.const 1))
    (prim_conj.comp (prim_rel.comp (addC 3 hj) (Primrec.const 0))
    (prim_conj.comp (prim_rel.comp (Primrec.const 2) (Primrec.const 0))
      (prim_rel.comp (addC 3 (addC 3 hd)) (Primrec.const 0))))))))))

theorem prim_eqAt : Primrec₂ eqAt := by
  change Primrec (fun p : (Nat × Nat) × Nat => eqAt p.1 p.2)
  unfold eqAt
  exact prim_equal.comp
    (prim_rename.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
    (prim_rename.comp Primrec.snd (Primrec.snd.comp Primrec.fst))

abbrev Table := List Formula

def relTable (k : Nat) (p : Nat × Nat) : Table := (List.range k).map (relAt p)
def eqTable (k : Nat) (p : Nat × Nat) : Table := (List.range k).map (eqAt p)
def botTable (k : Nat) : Table := (List.range k).map (fun _ => Formula.bot)
def impAt (p : Table × Table) (d : Nat) : Formula :=
  .imp (p.1.getD d .bot) (p.2.getD d .bot)
def allAt (l : Table) (d : Nat) : Formula :=
  .all (.imp (.rel 0 (d+1)) (l.getD (d+1) .bot))
def impTable (k : Nat) (p : Table × Table) : Table := (List.range k).map (impAt p)
def allTable (k : Nat) (l : Table) : Table := (List.range k).map (allAt l)

theorem prim_relTable : Primrec₂ relTable := by
  change Primrec (fun p : Nat × (Nat × Nat) => relTable p.1 p.2)
  unfold relTable
  exact Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (prim_relAt.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)

theorem prim_eqTable : Primrec₂ eqTable := by
  change Primrec (fun p : Nat × (Nat × Nat) => eqTable p.1 p.2)
  unfold eqTable
  exact Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (prim_eqAt.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)

theorem prim_botTable : Primrec botTable :=
  Primrec.list_map Primrec.list_range (Primrec₂.const Formula.bot)

theorem prim_impAt : Primrec₂ impAt := by
  change Primrec (fun p : (Table × Table) × Nat => impAt p.1 p.2)
  unfold impAt
  exact prim_imp.comp
    ((Primrec.list_getD Formula.bot).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    ((Primrec.list_getD Formula.bot).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

theorem prim_allAt : Primrec₂ allAt := by
  change Primrec (fun p : Table × Nat => allAt p.1 p.2)
  unfold allAt
  exact prim_all.comp (prim_imp.comp
    (prim_rel.comp (Primrec.const 0) (Primrec.succ.comp Primrec.snd))
    ((Primrec.list_getD Formula.bot).comp Primrec.fst (Primrec.succ.comp Primrec.snd)))

theorem prim_impTable : Primrec₂ impTable := by
  change Primrec (fun p : Nat × (Table × Table) => impTable p.1 p.2)
  unfold impTable
  exact Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (prim_impAt.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)

theorem prim_allTable : Primrec₂ allTable := by
  change Primrec (fun p : Nat × Table => allTable p.1 p.2)
  unfold allTable
  exact Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (prim_allAt.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)

def table (k : Nat) (f : Formula) : Table :=
  foldFormula (relTable k) (eqTable k) (botTable k) (impTable k) (allTable k) f

theorem prim_table : Primrec₂ table := by
  change Primrec (fun p : Nat × Formula => table p.1 p.2)
  unfold table
  exact prim_foldFormula (fun p : Nat × Formula => p.2)
    (fun p => relTable p.1) (fun p => eqTable p.1) (fun p => botTable p.1)
    (fun p => impTable p.1) (fun p => allTable p.1)
    Primrec.snd
    (prim_relTable.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
    (prim_eqTable.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
    (prim_botTable.comp Primrec.fst)
    (prim_impTable.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
    (prim_allTable.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)

-- Every table lookup in the range is the corresponding map value.
theorem getD_range_map (k d : Nat) (g : Nat → Formula) (h : d < k) :
    ((List.range k).map g).getD d .bot = g d := by
  have hd : d < ((List.range k).map g).length := by simpa using h
  rw [List.getD_eq_getElem _ _ hd] <;> simp

-- Key invariant: enough table entries remain for all nested binders.
theorem table_correct (f : Formula) : ∀ k d : Nat, d + height f < k →
    (table k f).getD d .bot =
      V6.translate f d (d+1) (d+2) (d+3) (rename d) := by
  induction f with
  | rel i j =>
    intro k d h
    change ((List.range k).map (relAt (i,j))).getD d .bot = _
    rw [getD_range_map k d _ (by simpa [height] using h)] <;> rfl
  | equal i j =>
    intro k d h
    change ((List.range k).map (eqAt (i,j))).getD d .bot = _
    rw [getD_range_map k d _ (by simpa [height] using h)] <;> rfl
  | bot =>
    intro k d h
    change ((List.range k).map (fun _ => Formula.bot)).getD d .bot = _
    rw [getD_range_map k d _ (by simpa [height] using h)] <;> rfl
  | imp f g hf hg =>
    intro k d h
    change d + max (height f) (height g) < k at h
    have h1 : d + height f < k :=
      lt_of_le_of_lt (Nat.add_le_add_left (le_max_left _ _) d) h
    have h2 : d + height g < k :=
      lt_of_le_of_lt (Nat.add_le_add_left (le_max_right _ _) d) h
    have hd : d < k := by omega
    change ((List.range k).map (impAt (table k f, table k g))).getD d .bot = _
    rw [getD_range_map k d _ hd]
    change Formula.imp ((table k f).getD d .bot) ((table k g).getD d .bot) = _
    rw [hf k d h1, hg k d h2] <;> rfl
  | all f hf =>
    intro k d h
    change d + (height f + 1) < k at h
    have hd : d < k := by omega
    have h1 : (d+1) + height f < k := by omega
    change ((List.range k).map (allAt (table k f))).getD d .bot = _
    rw [getD_range_map k d _ hd]
    change Formula.all (Formula.imp (.rel 0 (d+1)) ((table k f).getD (d+1) .bot)) =
      Formula.all (Formula.imp (.rel 0 (d+1))
        (V6.translate f (d+1) ((d+1)+1) ((d+2)+1) ((d+3)+1)
          (V6.liftIndex (rename d))))
    rw [hf k (d+1) h1, lift_rename]

def translateZero (f : Formula) : Formula := (table (height f+1) f).getD 0 .bot

theorem translateZero_eq (f : Formula) :
    translateZero f = V6.translate f 0 1 2 3 (fun n => n+4) := by
  have h : rename 0 = (fun n : Nat => n+4) := by
    funext n
    simp [rename]
  calc
    translateZero f = V6.translate f 0 1 2 3 (rename 0) :=
      table_correct f (height f+1) 0 (by omega)
    _ = _ := by rw [h]

theorem prim_translateZero : Primrec translateZero := by
  unfold translateZero
  exact (Primrec.list_getD Formula.bot).comp
    (prim_table.comp (Primrec.succ.comp prim_height) Primrec.id) (Primrec.const 0)

theorem prim_translate : Primrec (fun f => V6.translate f 0 1 2 3 (fun n => n+4)) :=
  prim_translateZero.of_eq translateZero_eq

theorem prim_reduce : Primrec V6.reduce := by
  unfold V6.reduce
  exact prim_conj.comp (Primrec.const (V6.ex (.rel 0 1)))
    (prim_conj.comp (prim_guard_zero.comp prim_bound) prim_translate)

theorem computable_reduce : Computable V6.reduce := prim_reduce.to_comp

-- The source undecidability hypothesis of these lemmas is discharged in V14.
theorem oit_sat_undecidable (hs : ¬ ComputablePred GraphSat) :
    ¬ ComputablePred V6.OITSat :=
  V8.oit_sat_undecidable_coded computable_reduce hs

theorem oit_consequence_undecidable (hs : ¬ ComputablePred GraphSat) :
    ¬ ComputablePred V7.OITValid :=
  V8.oit_consequence_undecidable_coded computable_reduce hs

end V9
end OIT

#check OIT.V9.computable_reduce
#check OIT.V9.oit_sat_undecidable
#check OIT.V9.oit_consequence_undecidable
#print axioms OIT.V9.lift_rename
#print axioms OIT.V9.prim_height
#print axioms OIT.V9.prim_relAt
#print axioms OIT.V9.prim_table
#print axioms OIT.V9.table_correct
#print axioms OIT.V9.translateZero_eq
#print axioms OIT.V9.prim_translate
#print axioms OIT.V9.prim_reduce
#print axioms OIT.V9.computable_reduce
#print axioms OIT.V9.oit_sat_undecidable
#print axioms OIT.V9.oit_consequence_undecidable
-- Append this section to OIT_V9_Verified.lean, unchanged.
-- Draft: semantic and atomic-syntax bridge, NOT a full undecidability proof.
-- No new axioms or sorry. Lean compilation is still required.
namespace OIT
namespace RelationalBridge
open DyadicV4

-- Four ternary predicates; unary and binary predicates can be padded
-- by repeating an argument. For example Z(x) = P 0 x x x.
abbrev Signature (X : Type) := Fin 4 → X → X → X → Prop

inductive Node (X : Type) where
  | vertex : X → Node X
  | vertexTag : Node X
  | tag : Fin 4 → Node X
  | pos : Fin 3 → Node X
  | row : Fin 4 → X → X → X → Node X
  | slot : Fin 4 → X → X → X → Fin 3 → Node X

def arg {X : Type} (i : Fin 3) (a b c : X) : X :=
  if i = 0 then a else if i = 1 then b else c

def edge {X : Type} (P : Signature X) : Node X → Node X → Prop
  | .vertex _, .vertexTag => True
  | .row k a b c, .tag l => k = l ∧ P k a b c
  | .row k a b c, .slot l u v w _ => k = l ∧ a = u ∧ b = v ∧ c = w
  | .slot _ _ _ _ i, .pos j => i = j
  | .slot _ a b c i, .vertex x => arg i a b c = x
  | _, _ => False

def SlotRead {Y : Type} (G : Y → Y → Prop) (r p x : Y) : Prop :=
  ∃ s, G r s ∧ G s p ∧ G s x

def Read {Y : Type} (G : Y → Y → Prop)
    (t p0 p1 p2 a b c : Y) : Prop :=
  ∃ r, G r t ∧ SlotRead G r p0 a ∧
    SlotRead G r p1 b ∧ SlotRead G r p2 c

theorem vertex_domain {X : Type} (P : Signature X) (n : Node X) :
    edge P n .vertexTag ↔ ∃ x, Node.vertex x = n := by
  cases n <;> simp [edge]

theorem slot_iff {X : Type} (P : Signature X) (k : Fin 4)
    (a b c : X) (i : Fin 3) (x : X) :
    SlotRead (edge P) (.row k a b c) (.pos i) (.vertex x) ↔
      arg i a b c = x := by
  constructor
  · rintro ⟨s, hrs, hp, hx⟩
    cases s with
    | vertex _ => exact False.elim hp
    | vertexTag => exact False.elim hp
    | tag _ => exact False.elim hp
    | pos _ => exact False.elim hp
    | row _ _ _ _ => exact False.elim hp
    | slot l u v w j =>
      change k = l ∧ a = u ∧ b = v ∧ c = w at hrs
      change j = i at hp
      change arg j u v w = x at hx
      rcases hrs with ⟨hkl, hau, hbv, hcw⟩
      subst l
      subst u
      subst v
      subst w
      subst j
      exact hx
  · intro h
    exact ⟨.slot k a b c i, ⟨rfl, rfl, rfl, rfl⟩, rfl, h⟩

theorem read_iff {X : Type} (P : Signature X) (k : Fin 4) (a b c : X) :
    Read (edge P) (.tag k) (.pos 0) (.pos 1) (.pos 2)
      (.vertex a) (.vertex b) (.vertex c) ↔ P k a b c := by
  constructor
  · rintro ⟨r, ht, h0, h1, h2⟩
    cases r with
    | vertex _ => exact False.elim ht
    | vertexTag => exact False.elim ht
    | tag _ => exact False.elim ht
    | pos _ => exact False.elim ht
    | slot _ _ _ _ _ => exact False.elim ht
    | row l u v w =>
      change l = k ∧ P l u v w at ht
      rcases ht with ⟨hk, hP⟩
      subst l
      have ha : u = a := by
        simpa [arg] using (slot_iff P k u v w 0 a).mp h0
      have hb : v = b := by
        simpa [arg] using (slot_iff P k u v w 1 b).mp h1
      have hc : w = c := by
        simpa [arg] using (slot_iff P k u v w 2 c).mp h2
      subst u
      subst v
      subst w
      exact hP
  · intro h
    refine ⟨.row k a b c, ⟨rfl, h⟩, ?_, ?_, ?_⟩
    · exact (slot_iff P k a b c 0 a).mpr (by simp [arg])
    · exact (slot_iff P k a b c 1 b).mpr (by simp [arg])
    · exact (slot_iff P k a b c 2 c).mpr (by simp [arg])

-- Actual target-language syntax, using the existing V6 derived connectives.
-- One fresh binder for the slot, shifting all pre-existing indices by one.
def slotAtom (r p x : Nat) : Formula :=
  V6.ex (V6.conj (.rel (r+1) 0)
    (V6.conj (.rel 0 (p+1)) (.rel 0 (x+1))))

theorem eval_slotAtom {Y : Type} (G : Y → Y → Prop) (ρ : Nat → Y)
    (r p x : Nat) :
    Eval G ρ (slotAtom r p x) ↔ SlotRead G (ρ r) (ρ p) (ρ x) := by
  simp only [slotAtom, V6.eval_ex, V6.eval_conj, Eval, push, SlotRead]

-- One fresh binder for the row, with a separately scoped slot for each position.
def atom (t p0 p1 p2 a b c : Nat) : Formula :=
  V6.ex (V6.conj (.rel 0 (t+1))
    (V6.conj (slotAtom 0 (p0+1) (a+1))
      (V6.conj (slotAtom 0 (p1+1) (b+1))
        (slotAtom 0 (p2+1) (c+1)))))

theorem eval_atom {Y : Type} (G : Y → Y → Prop) (ρ : Nat → Y)
    (t p0 p1 p2 a b c : Nat) :
    Eval G ρ (atom t p0 p1 p2 a b c) ↔
      Read G (ρ t) (ρ p0) (ρ p1) (ρ p2) (ρ a) (ρ b) (ρ c) := by
  simp only [atom, V6.eval_ex, V6.eval_conj, eval_slotAtom, Eval, push, Read]

-- The syntax really expresses the source predicate on the encoded graph.
theorem atom_roundtrip {X : Type} (P : Signature X) (ρ : Nat → Node X)
    (t p0 p1 p2 a b c : Nat) (k : Fin 4) (x y z : X)
    (ht : ρ t = .tag k) (hp0 : ρ p0 = .pos 0)
    (hp1 : ρ p1 = .pos 1) (hp2 : ρ p2 = .pos 2)
    (ha : ρ a = .vertex x) (hb : ρ b = .vertex y) (hc : ρ c = .vertex z) :
    Eval (edge P) ρ (atom t p0 p1 p2 a b c) ↔ P k x y z := by
  rw [eval_atom, ht, hp0, hp1, hp2, ha, hb, hc]
  exact read_iff P k x y z

end RelationalBridge
end OIT

#print axioms OIT.RelationalBridge.vertex_domain
#print axioms OIT.RelationalBridge.slot_iff
#print axioms OIT.RelationalBridge.read_iff
#print axioms OIT.RelationalBridge.eval_slotAtom
#print axioms OIT.RelationalBridge.eval_atom
#print axioms OIT.RelationalBridge.atom_roundtrip

namespace OIT
namespace RelationalBridge
open DyadicV4

-- Source relational language: four ternary relations, equality, and FOL.
inductive RFormula where
  | rel : Fin 4 → Nat → Nat → Nat → RFormula
  | equal : Nat → Nat → RFormula
  | bot : RFormula
  | imp : RFormula → RFormula → RFormula
  | all : RFormula → RFormula

def REval {X : Type} (P : Signature X) (ρ : Nat → X) : RFormula → Prop
  | .rel k a b c => P k (ρ a) (ρ b) (ρ c)
  | .equal a b => ρ a = ρ b
  | .bot => False
  | .imp f g => REval P ρ f → REval P ρ g
  | .all f => ∀ x, REval P (push x ρ) f

def REvalOn {Y : Type} (V : Y → Prop) (P : Signature Y)
    (ρ : Nat → Y) : RFormula → Prop
  | .rel k a b c => P k (ρ a) (ρ b) (ρ c)
  | .equal a b => ρ a = ρ b
  | .bot => False
  | .imp f g => REvalOn V P ρ f → REvalOn V P ρ g
  | .all f => ∀ y, V y → REvalOn V P (push y ρ) f

theorem relational_eval_iff {X Y : Type} (P : Signature X) (V : Y → Prop)
    (Q : Signature Y) (i : X → Y) (hi : Function.Injective i)
    (hV : ∀ y, V y ↔ ∃ x, i x = y)
    (hP : ∀ k x y z, Q k (i x) (i y) (i z) ↔ P k x y z) :
    ∀ (f : RFormula) (ρ : Nat → X),
      REval P ρ f ↔ REvalOn V Q (fun n => i (ρ n)) f := by
  intro f
  induction f with
  | rel k a b c =>
    intro ρ
    exact (hP k (ρ a) (ρ b) (ρ c)).symm
  | equal a b =>
    intro ρ
    exact ⟨fun h => congrArg i h, fun h => hi h⟩
  | bot => intro ρ; rfl
  | imp f g ihf ihg =>
    intro ρ
    change (REval P ρ f → REval P ρ g) ↔
      (REvalOn V Q (fun n => i (ρ n)) f → REvalOn V Q (fun n => i (ρ n)) g)
    rw [ihf ρ, ihg ρ]
  | all f ih =>
    intro ρ
    change (∀ x, REval P (push x ρ) f) ↔
      (∀ y, V y → REvalOn V Q (push y (fun n => i (ρ n))) f)
    constructor
    · intro h y hy
      obtain ⟨x, rfl⟩ := (hV y).mp hy
      rw [← push_map i x ρ]
      exact (ih (push x ρ)).mp (h x)
    · intro h x
      apply (ih (push x ρ)).mpr
      rw [push_map i x ρ]
      exact h (i x) ((hV (i x)).mpr ⟨x, rfl⟩)

-- All old indices are shifted under a universal binder; bound variables
-- are restricted to the interpreted domain.
def rtranslate : RFormula → Nat → (Fin 4 → Nat) → Nat → Nat → Nat →
    (Nat → Nat) → Formula
  | .rel k a b c, _, t, p0, p1, p2, r => atom (t k) p0 p1 p2 (r a) (r b) (r c)
  | .equal a b, _, _, _, _, _, r => .equal (r a) (r b)
  | .bot, _, _, _, _, _, _ => .bot
  | .imp f g, d, t, p0, p1, p2, r =>
    .imp (rtranslate f d t p0 p1 p2 r) (rtranslate g d t p0 p1 p2 r)
  | .all f, d, t, p0, p1, p2, r =>
    .all (.imp (.rel 0 (d+1))
      (rtranslate f (d+1) (fun k => t k+1) (p0+1) (p1+1) (p2+1) (V6.liftIndex r)))

theorem rtranslation_correct {Y : Type} (G : Y → Y → Prop) (f : RFormula) :
    ∀ (d : Nat) (t : Fin 4 → Nat) (p0 p1 p2 : Nat) (r : Nat → Nat) (ρ : Nat → Y),
      Eval G ρ (rtranslate f d t p0 p1 p2 r) ↔
      REvalOn (fun v => G v (ρ d))
        (fun k => Read G (ρ (t k)) (ρ p0) (ρ p1) (ρ p2)) (fun n => ρ (r n)) f := by
  induction f with
  | rel k a b c =>
    intro d t p0 p1 p2 r ρ
    exact eval_atom G ρ (t k) p0 p1 p2 (r a) (r b) (r c)
  | equal a b => intro d t p0 p1 p2 r ρ; rfl
  | bot => intro d t p0 p1 p2 r ρ; rfl
  | imp f g ihf ihg =>
    intro d t p0 p1 p2 r ρ
    change (Eval G ρ (rtranslate f d t p0 p1 p2 r) →
      Eval G ρ (rtranslate g d t p0 p1 p2 r)) ↔
      (REvalOn _ _ _ f → REvalOn _ _ _ g)
    rw [ihf d t p0 p1 p2 r ρ, ihg d t p0 p1 p2 r ρ]
  | all f ih =>
    intro d t p0 p1 p2 r ρ
    change (∀ y, G y (ρ d) → Eval G (push y ρ)
      (rtranslate f (d+1) (fun k => t k+1) (p0+1) (p1+1) (p2+1) (V6.liftIndex r))) ↔
      (∀ y, G y (ρ d) → REvalOn (fun v => G v (ρ d))
        (fun k => Read G (ρ (t k)) (ρ p0) (ρ p1) (ρ p2)) (push y (fun n => ρ (r n))) f)
    have step (y : Y) :
        Eval G (push y ρ)
          (rtranslate f (d+1) (fun k => t k+1) (p0+1) (p1+1) (p2+1) (V6.liftIndex r)) ↔
        REvalOn (fun v => G v (ρ d))
          (fun k => Read G (ρ (t k)) (ρ p0) (ρ p1) (ρ p2)) (push y (fun n => ρ (r n))) f := by
      have he : (fun n => push y ρ (V6.liftIndex r n)) = push y (fun n => ρ (r n)) := by
        funext n
        cases n <;> rfl
      have h := ih (d+1) (fun k => t k+1) (p0+1) (p1+1) (p2+1) (V6.liftIndex r) (push y ρ)
      rw [he] at h
      exact h
    exact ⟨fun h y hy => (step y).mp (h y hy), fun h y hy => (step y).mpr (h y hy)⟩

-- Forward and reverse semantic interpretation for every source formula.
theorem encoded_relational_eval_iff {X : Type} (P : Signature X)
    (f : RFormula) (ρ : Nat → X) :
    REval P ρ f ↔ REvalOn (fun v => edge P v .vertexTag)
      (fun k => Read (edge P) (.tag k) (.pos 0) (.pos 1) (.pos 2))
      (fun n => Node.vertex (ρ n)) f := by
  apply relational_eval_iff P _ _ Node.vertex
  · intro x y h
    injection h
  · exact vertex_domain P
  · exact read_iff P

-- Stronger than the atomic test: the translated syntax preserves all
-- connectives and quantifiers, including nested ones, with assigned tags.
theorem formula_roundtrip {X : Type} (P : Signature X) (f : RFormula)
    (σ : Nat → X) (ρ : Nat → Node X) (d : Nat) (t : Fin 4 → Nat)
    (p0 p1 p2 : Nat) (r : Nat → Nat)
    (hd : ρ d = .vertexTag) (ht : ∀ k, ρ (t k) = .tag k)
    (hp0 : ρ p0 = .pos 0) (hp1 : ρ p1 = .pos 1) (hp2 : ρ p2 = .pos 2)
    (hr : ∀ n, ρ (r n) = .vertex (σ n)) :
    Eval (edge P) ρ (rtranslate f d t p0 p1 p2 r) ↔ REval P σ f := by
  rw [rtranslation_correct, hd, hp0, hp1, hp2]
  have hrels : (fun k => Read (edge P) (ρ (t k)) (.pos 0) (.pos 1) (.pos 2)) =
      (fun k => Read (edge P) (.tag k) (.pos 0) (.pos 1) (.pos 2)) := by
    funext k
    rw [ht k]
  have hvars : (fun n => ρ (r n)) = (fun n => Node.vertex (σ n)) := funext hr
  rw [hrels, hvars]
  exact (encoded_relational_eval_iff P f σ).symm

end RelationalBridge
end OIT

#check OIT.RelationalBridge.rtranslation_correct
#check OIT.RelationalBridge.formula_roundtrip
#print axioms OIT.RelationalBridge.relational_eval_iff
#print axioms OIT.RelationalBridge.rtranslation_correct
#print axioms OIT.RelationalBridge.encoded_relational_eval_iff
#print axioms OIT.RelationalBridge.formula_roundtrip

namespace OIT
namespace RelationalBridge
open DyadicV4

-- A computable overestimate of the free de Bruijn indices.
def rbound : RFormula → Nat
  | .rel _ a b c => max (max a b) c + 1
  | .equal a b => max a b + 1
  | .bot => 0
  | .imp f g => max (rbound f) (rbound g)
  | .all f => rbound f

theorem revalOn_agree {X : Type} (V : X → Prop) (P : Signature X)
    (f : RFormula) : ∀ (ρ σ : Nat → X),
      (∀ i, i < rbound f → ρ i = σ i) →
      (REvalOn V P ρ f ↔ REvalOn V P σ f) := by
  induction f with
  | rel k a b c =>
    intro ρ σ h
    have ha : a < rbound (.rel k a b c) := by
      change a < max (max a b) c + 1
      exact Nat.lt_succ_of_le (le_trans (le_max_left _ _) (le_max_left _ _))
    have hb : b < rbound (.rel k a b c) := by
      change b < max (max a b) c + 1
      exact Nat.lt_succ_of_le (le_trans (le_max_right _ _) (le_max_left _ _))
    have hc : c < rbound (.rel k a b c) := by
      change c < max (max a b) c + 1
      exact Nat.lt_succ_of_le (le_max_right _ _)
    change P k (ρ a) (ρ b) (ρ c) ↔ P k (σ a) (σ b) (σ c)
    rw [h a ha, h b hb, h c hc]
  | equal a b =>
    intro ρ σ h
    have ha : a < rbound (.equal a b) := by
      change a < max a b + 1
      exact Nat.lt_succ_of_le (le_max_left _ _)
    have hb : b < rbound (.equal a b) := by
      change b < max a b + 1
      exact Nat.lt_succ_of_le (le_max_right _ _)
    change (ρ a = ρ b) ↔ (σ a = σ b)
    rw [h a ha, h b hb]
  | bot => intro ρ σ h; rfl
  | imp f g ihf ihg =>
    intro ρ σ h
    have hf : ∀ i, i < rbound f → ρ i = σ i := by
      intro i hi
      exact h i (lt_of_lt_of_le hi (le_max_left _ _))
    have hg : ∀ i, i < rbound g → ρ i = σ i := by
      intro i hi
      exact h i (lt_of_lt_of_le hi (le_max_right _ _))
    change (REvalOn V P ρ f → REvalOn V P ρ g) ↔
      (REvalOn V P σ f → REvalOn V P σ g)
    rw [ihf ρ σ hf, ihg ρ σ hg]
  | all f ih =>
    intro ρ σ h
    have hp (y : X) : ∀ i, i < rbound f → push y ρ i = push y σ i := by
      intro i hi
      cases i with
      | zero => rfl
      | succ n =>
        change ρ n = σ n
        apply h
        change n < rbound f
        omega
    change (∀ y, V y → REvalOn V P (push y ρ) f) ↔
      (∀ y, V y → REvalOn V P (push y σ) f)
    exact ⟨fun h₁ y hy => (ih _ _ (hp y)).mp (h₁ y hy),
      fun h₂ y hy => (ih _ _ (hp y)).mpr (h₂ y hy)⟩

-- Eight reserved indices: domain tag, four predicate tags, three positions.
def rguard : Nat → Formula
  | 0 => .imp .bot .bot
  | n+1 => V6.conj (.rel (n+8) 0) (rguard n)

theorem rguard_correct {X : Type} (G : X → X → Prop) (ρ : Nat → X)
    (n : Nat) : Eval G ρ (rguard n) ↔
      ∀ i, i < n → G (ρ (i+8)) (ρ 0) := by
  induction n with
  | zero =>
    constructor
    · intro _ i hi
      exact (Nat.not_lt_zero i hi).elim
    · intro _ h
      exact h
  | succ n ih =>
    change Eval G ρ (V6.conj (.rel (n+8) 0) (rguard n)) ↔ _
    rw [V6.eval_conj, ih]
    change (G (ρ (n+8)) (ρ 0) ∧ ∀ i, i < n → G (ρ (i+8)) (ρ 0)) ↔ _
    constructor
    · rintro ⟨hn, hprev⟩ i hi
      by_cases he : i = n
      · subst i; exact hn
      · exact hprev i (by omega)
    · intro h
      exact ⟨h n (by omega), fun i hi => h i (by omega)⟩

def RSat (f : RFormula) : Prop :=
  ∃ (X : Type) (P : Signature X) (σ : Nat → X), REval P σ f

def rreduce (f : RFormula) : Formula :=
  V6.conj (V6.ex (.rel 0 1))
    (V6.conj (rguard (rbound f))
      (rtranslate f 0 (fun k => k.val+1) 5 6 7 (fun n => n+8)))

-- Explicit assignment to reserved variables and all source variables.
def tagAssignment {X : Type} (σ : Nat → X) : Nat → Node X :=
  push .vertexTag
    (push (.tag 0) (push (.tag 1) (push (.tag 2) (push (.tag 3)
      (push (.pos 0) (push (.pos 1) (push (.pos 2) (fun n => .vertex (σ n)))))))))

theorem relational_equisatisfiability (f : RFormula) :
    RSat f ↔ GraphSat (rreduce f) := by
  constructor
  · rintro ⟨X, P, σ, hf⟩
    let ρ := tagAssignment σ
    refine ⟨Node X, edge P, ρ, ?_⟩
    unfold rreduce
    apply (V6.eval_conj _ _ _ _).mpr
    constructor
    · apply (V6.eval_ex _ _ _).mpr
      exact ⟨Node.vertex (σ 0), trivial⟩
    · apply (V6.eval_conj _ _ _ _).mpr
      constructor
      · apply (rguard_correct (edge P) ρ (rbound f)).mpr
        intro i hi
        change edge P (Node.vertex (σ i)) Node.vertexTag
        trivial
      · apply (formula_roundtrip P f σ ρ 0 (fun k => k.val+1) 5 6 7
          (fun n => n+8) rfl ?_ rfl rfl rfl ?_).mpr hf
        · intro k
          fin_cases k <;> rfl
        · intro n
          rfl
  · rintro ⟨Y, G, ρ, hf⟩
    unfold rreduce at hf
    obtain ⟨hn, hrest⟩ := (V6.eval_conj _ _ _ _).mp hf
    obtain ⟨v, hv⟩ := (V6.eval_ex _ _ _).mp hn
    change G v (ρ 0) at hv
    obtain ⟨hg, ht⟩ := (V6.eval_conj _ _ _ _).mp hrest
    have hg' := (rguard_correct G ρ (rbound f)).mp hg
    have ht' := (rtranslation_correct G f 0 (fun k => k.val+1) 5 6 7
      (fun n => n+8) ρ).mp ht
    let V : Y → Prop := fun y => G y (ρ 0)
    let Q : Signature Y := fun k => Read G (ρ (k.val+1)) (ρ 5) (ρ 6) (ρ 7)
    let σ : Nat → Y := fun i => if i < rbound f then ρ (i+8) else v
    have hσ : ∀ i, V (σ i) := by
      intro i
      by_cases hi : i < rbound f
      · simpa [σ, V, hi] using hg' i hi
      · simpa [σ, V, hi] using hv
    have hagree : ∀ i, i < rbound f → ρ (i+8) = σ i := by
      intro i hi
      simp [σ, hi]
    have heval : REvalOn V Q σ f :=
      (revalOn_agree V Q f (fun i => ρ (i+8)) σ hagree).mp ht'
    let X := {y : Y // V y}
    let i : X → Y := Subtype.val
    let P : Signature X := fun k a b c => Q k (i a) (i b) (i c)
    let τ : Nat → X := fun n => ⟨σ n, hσ n⟩
    have hi : Function.Injective i := by
      intro a b h
      exact Subtype.ext h
    have hV : ∀ y, V y ↔ ∃ x : X, i x = y := by
      intro y
      constructor
      · intro hy
        exact ⟨⟨y, hy⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        exact x.property
    have hP : ∀ k a b c, Q k (i a) (i b) (i c) ↔ P k a b c := by
      intros; rfl
    refine ⟨X, P, τ, ?_⟩
    apply (relational_eval_iff P V Q i hi hV hP f τ).mpr
    exact heval

theorem relational_oit_equisatisfiability (f : RFormula) :
    RSat f ↔ V6.OITSat (V6.reduce (rreduce f)) :=
  (relational_equisatisfiability f).trans (V6.syntax_equisatisfiability (rreduce f))

end RelationalBridge
end OIT

#check OIT.RelationalBridge.relational_equisatisfiability
#check OIT.RelationalBridge.relational_oit_equisatisfiability
#print axioms OIT.RelationalBridge.revalOn_agree
#print axioms OIT.RelationalBridge.rguard_correct
#print axioms OIT.RelationalBridge.relational_equisatisfiability
#print axioms OIT.RelationalBridge.relational_oit_equisatisfiability

/-! RelationalBridge V10: primitive recursive relational reduction.
Reuses V8 coding and V9 depth tables. No admitted proofs.
V14 discharges the source undecidability premise of this module. -/
namespace OIT
namespace RelationalComputability
open DyadicV4 RelationalBridge V8

-- A bijective syntax coding: four relation tags and three indices fit in
-- two natural numbers. This coding never consults formula truth.
def packR : RFormula → Formula
  | .rel k a b c => .rel (Nat.pair (4*a+k.val) b) c
  | .equal a b => .equal a b
  | .bot => .bot
  | .imp f g => .imp (packR f) (packR g)
  | .all f => .all (packR f)

def unpackR : Formula → RFormula
  | .rel i j => .rel ⟨(Nat.unpair i).1 % 4, Nat.mod_lt _ (by decide)⟩
      ((Nat.unpair i).1 / 4) (Nat.unpair i).2 j
  | .equal a b => .equal a b
  | .bot => .bot
  | .imp f g => .imp (unpackR f) (unpackR g)
  | .all f => .all (unpackR f)

theorem unpackR_packR (f : RFormula) : unpackR (packR f) = f := by
  induction f with
  | rel k a b c =>
    simp only [packR, unpackR, Nat.unpair_pair, Prod.fst, Prod.snd]
    have hk := k.isLt
    have hmod : (4*a+k.val)%4 = k.val := by omega
    have hdiv : (4*a+k.val)/4 = a := by omega
    have he : (⟨(4*a+k.val)%4, Nat.mod_lt _ (by decide)⟩ : Fin 4) = k := Fin.ext hmod
    rw [he, hdiv]
  | equal a b => rfl
  | bot => rfl
  | imp f g hf hg => simp [packR, unpackR, hf, hg]
  | all f hf => simp [packR, unpackR, hf]

theorem packR_unpackR (f : Formula) : packR (unpackR f) = f := by
  induction f with
  | rel i j =>
    change Formula.rel (Nat.pair (4*((Nat.unpair i).1/4)+(Nat.unpair i).1%4) (Nat.unpair i).2) j = .rel i j
    have h : 4*((Nat.unpair i).1/4)+(Nat.unpair i).1%4 = (Nat.unpair i).1 := by omega
    rw [h, Nat.pair_unpair]
  | equal a b => rfl
  | bot => rfl
  | imp f g hf hg => simp [packR, unpackR, hf, hg]
  | all f hf => simp [packR, unpackR, hf]

def coding : RFormula ≃ Formula where
  toFun := packR
  invFun := unpackR
  left_inv := unpackR_packR
  right_inv := packR_unpackR

instance relationalPrimcodable : Primcodable RFormula :=
  Primcodable.ofEquiv Formula coding

theorem prim_packR : Primrec packR := by
  exact Primrec.of_equiv (e := coding)

theorem prim_unpackR : Primrec unpackR := by
  exact Primrec.of_equiv_symm (e := coding)

-- Primitive-recursive atomic constructors and index decoding.
def rename8 (d n : Nat) : Nat := if n < d then n else n+8

theorem lift_rename8 (d : Nat) : V6.liftIndex (rename8 d) = rename8 (d+1) := by
  funext n
  cases n with
  | zero => simp [V6.liftIndex, rename8]
  | succ n =>
    by_cases h : n < d
    · have h' : n+1 < d+1 := by omega
      simp [V6.liftIndex, rename8, h, h']
    · have h' : ¬ n+1 < d+1 := by omega
      simp [V6.liftIndex, rename8, h, h'] <;> omega

theorem prim_rename8 : Primrec₂ rename8 := by
  change Primrec (fun p : Nat × Nat => if p.2 < p.1 then p.2 else p.2+8)
  exact Primrec.ite (Primrec.nat_lt.comp Primrec.snd Primrec.fst)
    Primrec.snd (Primrec.nat_add.comp Primrec.snd (Primrec.const 8))

def readTag (i : Nat) : Nat := (Nat.unpair i).1 % 4
def readA (i : Nat) : Nat := (Nat.unpair i).1 / 4
def readB (i : Nat) : Nat := (Nat.unpair i).2

theorem prim_readTag : Primrec readTag :=
  Primrec.nat_mod.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 4)
theorem prim_readA : Primrec readA :=
  Primrec.nat_div.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 4)
theorem prim_readB : Primrec readB := Primrec.snd.comp Primrec.unpair

private theorem addConst {α : Type} [Primcodable α] {f : α → Nat}
    (hf : Primrec f) (c : Nat) : Primrec (fun x => f x+c) :=
  Primrec.nat_add.comp hf (Primrec.const c)

private theorem prim_slot {α : Type} [Primcodable α] {r p x : α → Nat}
    (hr : Primrec r) (hp : Primrec p) (hx : Primrec x) :
    Primrec (fun a => slotAtom (r a) (p a) (x a)) := by
  unfold slotAtom
  exact prim_ex.comp (prim_conj.comp
    (prim_rel.comp (addConst hr 1) (Primrec.const 0))
    (prim_conj.comp (prim_rel.comp (Primrec.const 0) (addConst hp 1))
      (prim_rel.comp (Primrec.const 0) (addConst hx 1))))

private theorem prim_atom {α : Type} [Primcodable α]
    {t p0 p1 p2 a b c : α → Nat}
    (ht : Primrec t) (h0 : Primrec p0) (h1 : Primrec p1) (h2 : Primrec p2)
    (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec (fun x => RelationalBridge.atom (t x) (p0 x) (p1 x) (p2 x) (a x) (b x) (c x)) := by
  unfold RelationalBridge.atom
  exact prim_ex.comp (prim_conj.comp
    (prim_rel.comp (Primrec.const 0) (addConst ht 1))
    (prim_conj.comp (prim_slot (Primrec.const 0) (addConst h0 1) (addConst ha 1))
      (prim_conj.comp (prim_slot (Primrec.const 0) (addConst h1 1) (addConst hb 1))
        (prim_slot (Primrec.const 0) (addConst h2 1) (addConst hc 1)))))

def relAt (p : Nat × Nat) (d : Nat) : Formula :=
  RelationalBridge.atom (readTag p.1+1+d) (5+d) (6+d) (7+d)
    (rename8 d (readA p.1)) (rename8 d (readB p.1)) (rename8 d p.2)

def eqAt (p : Nat × Nat) (d : Nat) : Formula :=
  .equal (rename8 d p.1) (rename8 d p.2)

theorem prim_relAt : Primrec₂ relAt := by
  let A := (Nat × Nat) × Nat
  have hd : Primrec (fun p : A => p.2) := Primrec.snd
  have hi : Primrec (fun p : A => p.1.1) := Primrec.fst.comp Primrec.fst
  have hj : Primrec (fun p : A => p.1.2) := Primrec.snd.comp Primrec.fst
  change Primrec (fun p : A => relAt p.1 p.2)
  unfold relAt
  exact prim_atom (Primrec.nat_add.comp (addConst (prim_readTag.comp hi) 1) hd)
    (Primrec.nat_add.comp (Primrec.const 5) hd)
    (Primrec.nat_add.comp (Primrec.const 6) hd)
    (Primrec.nat_add.comp (Primrec.const 7) hd)
    (prim_rename8.comp hd (prim_readA.comp hi))
    (prim_rename8.comp hd (prim_readB.comp hi)) (prim_rename8.comp hd hj)

theorem prim_eqAt : Primrec₂ eqAt := by
  change Primrec (fun p : (Nat × Nat) × Nat => eqAt p.1 p.2)
  unfold eqAt
  exact prim_equal.comp
    (prim_rename8.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
    (prim_rename8.comp Primrec.snd (Primrec.snd.comp Primrec.fst))

-- Reuse the verified V9 table operations for implication and quantification.
def relTable (k : Nat) (p : Nat × Nat) : V9.Table := (List.range k).map (relAt p)
def eqTable (k : Nat) (p : Nat × Nat) : V9.Table := (List.range k).map (eqAt p)

theorem prim_relTable : Primrec₂ relTable := by
  change Primrec (fun p : Nat × (Nat × Nat) => relTable p.1 p.2)
  unfold relTable
  exact Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (prim_relAt.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)

theorem prim_eqTable : Primrec₂ eqTable := by
  change Primrec (fun p : Nat × (Nat × Nat) => eqTable p.1 p.2)
  unfold eqTable
  exact Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (prim_eqAt.comp₂ (Primrec.snd.comp₂ Primrec₂.left) Primrec₂.right)

def rtable (k : Nat) (f : Formula) : V9.Table :=
  foldFormula (relTable k) (eqTable k) (V9.botTable k) (V9.impTable k) (V9.allTable k) f

theorem prim_rtable : Primrec₂ rtable := by
  change Primrec (fun p : Nat × Formula => rtable p.1 p.2)
  unfold rtable
  exact prim_foldFormula (fun p : Nat × Formula => p.2)
    (fun p => relTable p.1) (fun p => eqTable p.1) (fun p => V9.botTable p.1)
    (fun p => V9.impTable p.1) (fun p => V9.allTable p.1)
    Primrec.snd
    (prim_relTable.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
    (prim_eqTable.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
    (V9.prim_botTable.comp Primrec.fst)
    (V9.prim_impTable.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)
    (V9.prim_allTable.comp₂ (Primrec.fst.comp₂ Primrec₂.left) Primrec₂.right)

theorem table_correct (f : RFormula) : ∀ k d : Nat, d + V9.height (packR f) < k →
    (rtable k (packR f)).getD d .bot =
      rtranslate f d (fun j => j.val+1+d) (5+d) (6+d) (7+d) (rename8 d) := by
  induction f with
  | rel j a b c =>
    intro k d h
    change ((List.range k).map (relAt (Nat.pair (4*a+j.val) b,c))).getD d .bot = _
    have hd : d < k := by simpa [packR, V9.height] using h
    rw [V9.getD_range_map k d _ hd]
    have hj := j.isLt
    have hm : (4*a+j.val)%4 = j.val := by omega
    have hv : (4*a+j.val)/4 = a := by omega
    simp [relAt, readTag, readA, readB, rtranslate, hm, hv]
  | equal a b =>
    intro k d h
    change ((List.range k).map (eqAt (a,b))).getD d .bot = _
    rw [V9.getD_range_map k d _ (by simpa [packR, V9.height] using h)] <;> rfl
  | bot =>
    intro k d h
    change ((List.range k).map (fun _ => Formula.bot)).getD d .bot = _
    rw [V9.getD_range_map k d _ (by simpa [packR, V9.height] using h)] <;> rfl
  | imp f g hf hg =>
    intro k d h
    change d + max (V9.height (packR f)) (V9.height (packR g)) < k at h
    have h1 : d + V9.height (packR f) < k :=
      lt_of_le_of_lt (Nat.add_le_add_left (le_max_left _ _) d) h
    have h2 : d + V9.height (packR g) < k :=
      lt_of_le_of_lt (Nat.add_le_add_left (le_max_right _ _) d) h
    have hd : d < k := by omega
    change ((List.range k).map (V9.impAt (rtable k (packR f), rtable k (packR g)))).getD d .bot = _
    rw [V9.getD_range_map k d _ hd]
    change Formula.imp ((rtable k (packR f)).getD d .bot) ((rtable k (packR g)).getD d .bot) = _
    rw [hf k d h1, hg k d h2] <;> rfl
  | all f hf =>
    intro k d h
    change d + (V9.height (packR f) + 1) < k at h
    have hd : d < k := by omega
    have h1 : (d+1) + V9.height (packR f) < k := by omega
    change ((List.range k).map (V9.allAt (rtable k (packR f)))).getD d .bot = _
    rw [V9.getD_range_map k d _ hd]
    change Formula.all (Formula.imp (.rel 0 (d+1)) ((rtable k (packR f)).getD (d+1) .bot)) =
      Formula.all (Formula.imp (.rel 0 (d+1))
        (rtranslate f (d+1) (fun j => (j.val+1+d)+1) ((5+d)+1) ((6+d)+1) ((7+d)+1)
          (V6.liftIndex (rename8 d))))
    rw [hf k (d+1) h1, lift_rename8]
    simp only [Nat.add_assoc]

def translateZero (f : Formula) : Formula :=
  (rtable (V9.height f+1) f).getD 0 .bot

theorem prim_translateZero : Primrec translateZero := by
  unfold translateZero
  exact (Primrec.list_getD Formula.bot).comp
    (prim_rtable.comp (Primrec.succ.comp V9.prim_height) Primrec.id) (Primrec.const 0)

theorem translateZero_eq (f : RFormula) :
    translateZero (packR f) = rtranslate f 0 (fun k => k.val+1) 5 6 7 (fun n => n+8) := by
  have h : rename8 0 = (fun n : Nat => n+8) := by
    funext n
    simp [rename8]
  calc
    translateZero (packR f) = rtranslate f 0 (fun k => k.val+1+0) (5+0) (6+0) (7+0) (rename8 0) :=
      table_correct f (V9.height (packR f)+1) 0 (by omega)
    _ = _ := by rw [h]

theorem prim_translate : Primrec (fun f : RFormula => rtranslate f 0 (fun k => k.val+1) 5 6 7 (fun n => n+8)) :=
  (prim_translateZero.comp prim_packR).of_eq translateZero_eq

-- Bounds and domain guards are also primitive recursive.
def boundAtom (p : Nat × Nat) : Nat := max (max (readA p.1) (readB p.1)) p.2 + 1

theorem prim_boundAtom : Primrec boundAtom := by
  unfold boundAtom
  exact Primrec.succ.comp (Primrec.nat_max.comp
    (Primrec.nat_max.comp (prim_readA.comp Primrec.fst) (prim_readB.comp Primrec.fst)) Primrec.snd)

def boundCode (f : Formula) : Nat := foldFormula boundAtom
  (fun p => max p.1 p.2+1) 0 (fun p => max p.1 p.2) id f

theorem prim_boundCode : Primrec boundCode := by
  unfold boundCode
  have he : Primrec (fun p : Nat × Nat => max p.1 p.2+1) :=
    Primrec.succ.comp (Primrec.nat_max.comp Primrec.fst Primrec.snd)
  exact prim_foldFormula (fun f : Formula => f) (fun _ => boundAtom)
    (fun _ p => max p.1 p.2+1) (fun _ => 0) (fun _ p => max p.1 p.2) (fun _ n => n)
    Primrec.id (prim_boundAtom.comp₂ Primrec₂.right) (he.comp₂ Primrec₂.right)
    (Primrec.const 0) ((Primrec.nat_max.comp Primrec.fst Primrec.snd).comp₂ Primrec₂.right)
    Primrec₂.right

theorem boundCode_eq (f : RFormula) : boundCode (packR f) = rbound f := by
  induction f with
  | rel k a b c =>
    have hk := k.isLt
    have h : (4*a+k.val)/4 = a := by omega
    simp [boundCode, foldFormula, packR, boundAtom, readA, readB, rbound, h]
  | equal a b => rfl
  | bot => rfl
  | imp f g hf hg =>
    change max (boundCode (packR f)) (boundCode (packR g)) = max (rbound f) (rbound g)
    rw [hf,hg]
  | all f hf => exact hf

theorem prim_rbound : Primrec rbound :=
  (prim_boundCode.comp prim_packR).of_eq boundCode_eq

theorem prim_rguard : Primrec rguard := by
  have hstep : Primrec₂ (fun n (f : Formula) => V6.conj (.rel (n+8) 0) f) :=
    prim_conj.comp₂
      (prim_rel.comp₂ (Primrec.nat_add.comp₂ Primrec₂.left (Primrec₂.const 8)) (Primrec₂.const 0))
      Primrec₂.right
  have h := Primrec.nat_rec₁ (.imp .bot .bot : Formula) hstep
  apply h.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    change V6.conj (.rel (n+8) 0) (Nat.rec (.imp .bot .bot) (fun k f => V6.conj (.rel (k+8) 0) f) n) = _
    rw [ih] <;> rfl

theorem prim_rreduce : Primrec rreduce := by
  unfold rreduce
  exact prim_conj.comp (Primrec.const (V6.ex (.rel 0 1)))
    (prim_conj.comp (prim_rguard.comp prim_rbound) prim_translate)

theorem computable_rreduce : Computable rreduce := prim_rreduce.to_comp

theorem relational_many_one_graph : ManyOneReducible RSat GraphSat :=
  ⟨rreduce, computable_rreduce, relational_equisatisfiability⟩

theorem relational_many_one_oit : ManyOneReducible RSat V6.OITSat :=
  ⟨fun f => V6.reduce (rreduce f), V9.computable_reduce.comp computable_rreduce,
    relational_oit_equisatisfiability⟩

theorem oit_sat_undecidable (hs : ¬ ComputablePred RSat) : ¬ ComputablePred V6.OITSat := by
  intro ht
  exact hs (ComputablePred.computable_of_manyOneReducible relational_many_one_oit ht)

theorem oit_consequence_undecidable (hs : ¬ ComputablePred RSat) : ¬ ComputablePred V7.OITValid := by
  intro hv
  exact oit_sat_undecidable hs (V7.oit_sat_computable_of_consequence V8.computable_neg hv)

end RelationalComputability
end OIT

#synth Primcodable OIT.RelationalBridge.RFormula
#check OIT.RelationalComputability.computable_rreduce
#check OIT.RelationalComputability.relational_many_one_oit
#check OIT.RelationalComputability.oit_consequence_undecidable
#print axioms OIT.RelationalComputability.unpackR_packR
#print axioms OIT.RelationalComputability.packR_unpackR
#print axioms OIT.RelationalComputability.relationalPrimcodable
#print axioms OIT.RelationalComputability.prim_packR
#print axioms OIT.RelationalComputability.prim_unpackR
#print axioms OIT.RelationalComputability.prim_rtable
#print axioms OIT.RelationalComputability.table_correct
#print axioms OIT.RelationalComputability.prim_translate
#print axioms OIT.RelationalComputability.prim_rbound
#print axioms OIT.RelationalComputability.prim_rguard
#print axioms OIT.RelationalComputability.prim_rreduce
#print axioms OIT.RelationalComputability.computable_rreduce
#print axioms OIT.RelationalComputability.relational_many_one_graph
#print axioms OIT.RelationalComputability.relational_many_one_oit
#print axioms OIT.RelationalComputability.oit_sat_undecidable
#print axioms OIT.RelationalComputability.oit_consequence_undecidable

/-! OIT V11a: source halting theorem and relational representation of
primitive-recursive programs. Historical semantic construction.
V12 and V13 supply the finite diagram and syntax; V14 supplies the
effective reduction from halting to non-RSat. All arithmetic and recursion
in this module are in the metatheory, not axioms of OIT. -/
namespace OIT
namespace V11
open RelationalBridge

abbrev Machine := Nat.Partrec.Code

def Halts (c : Machine) : Prop := (c.eval 0).Dom

theorem halting_undecidable : ¬ ComputablePred Halts :=
  ComputablePred.halting_problem 0

-- Input packs the time bound and the numeric code of the machine.
def bounded (n : Nat) : Nat :=
  Encodable.encode (Nat.Partrec.Code.evaln (Nat.unpair n).1
    (Denumerable.ofNat Machine (Nat.unpair n).2) 0)

def failure : Nat := Encodable.encode (none : Option Nat)

theorem prim_bounded : Primrec bounded := by
  have h1 : Primrec (fun n : Nat => (Nat.unpair n).1) :=
    Primrec.fst.comp Primrec.unpair
  have h2 : Primrec (fun n : Nat => Denumerable.ofNat Machine (Nat.unpair n).2) :=
    (Primrec.ofNat Machine).comp (Primrec.snd.comp Primrec.unpair)
  unfold bounded
  exact Primrec.encode.comp
    (Nat.Partrec.Code.primrec_evaln.comp ((h1.pair h2).pair (Primrec.const 0)))

theorem bounded_at_pair (k : Nat) (c : Machine) :
    bounded (Nat.pair k (Encodable.encode c)) = Encodable.encode (Nat.Partrec.Code.evaln k c 0) := by
  simp [bounded, Nat.unpair_pair, Denumerable.ofNat_encode]

theorem halts_iff_bounded (c : Machine) :
    Halts c ↔ ∃ k, bounded (Nat.pair k (Encodable.encode c)) ≠ failure := by
  constructor
  · intro hc
    obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hc
    obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
    refine ⟨k, ?_⟩
    rw [bounded_at_pair]
    intro h
    have he : Nat.Partrec.Code.evaln k c 0 = none :=
      Encodable.encode_injective h
    rw [he] at hk
    simpa using hk
  · rintro ⟨k, hk⟩
    rw [bounded_at_pair] at hk
    apply Part.dom_iff_mem.mpr
    cases he : Nat.Partrec.Code.evaln k c 0 with
    | none => exact (hk (by rw [he]; rfl)).elim
    | some y =>
      refine ⟨y, Nat.Partrec.Code.evaln_sound (k := k) ?_⟩
      rw [he]
      simp

-- A finite syntax for total primitive-recursive programs.
inductive Program where
  | zero : Program
  | succ : Program
  | left : Program
  | right : Program
  | pair : Program → Program → Program
  | comp : Program → Program → Program
  | prec : Program → Program → Program

def run : Program → Nat → Nat
  | .zero => fun _ => 0
  | .succ => Nat.succ
  | .left => fun n => (Nat.unpair n).1
  | .right => fun n => (Nat.unpair n).2
  | .pair f g => fun n => Nat.pair (run f n) (run g n)
  | .comp f g => fun n => run f (run g n)
  | .prec f g => Nat.unpaired fun a n =>
      Nat.rec (run f a) (fun j v => run g (Nat.pair a (Nat.pair j v))) n

theorem prim_has_program {f : Nat → Nat} (h : Nat.Primrec f) :
    ∃ p : Program, run p = f := by
  induction h with
  | zero => exact ⟨.zero, rfl⟩
  | succ => exact ⟨.succ, rfl⟩
  | left => exact ⟨.left, rfl⟩
  | right => exact ⟨.right, rfl⟩
  | pair hf hg ihf ihg =>
    obtain ⟨p, hp⟩ := ihf
    obtain ⟨q, hq⟩ := ihg
    exact ⟨.pair p q, by simp only [run, hp, hq]⟩
  | comp hf hg ihf ihg =>
    obtain ⟨p, hp⟩ := ihf
    obtain ⟨q, hq⟩ := ihg
    exact ⟨.comp p q, by simp only [run, hp, hq]⟩
  | prec hf hg ihf ihg =>
    obtain ⟨p, hp⟩ := ihf
    obtain ⟨q, hq⟩ := ihg
    exact ⟨.prec p q, by simp only [run, hp, hq]⟩

theorem bounded_has_program : ∃ p : Program, run p = bounded :=
  prim_has_program (Primrec.nat_iff.mp prim_bounded)

theorem run_prec_zero (f g : Program) (a : Nat) :
    run (.prec f g) (Nat.pair a 0) = run f a := by
  simp [run, Nat.unpaired, Nat.unpair_pair]

theorem run_prec_succ (f g : Program) (a n : Nat) :
    run (.prec f g) (Nat.pair a (n+1)) =
      run g (Nat.pair a (Nat.pair n (run (.prec f g) (Nat.pair a n)))) := by
  simp [run, Nat.unpaired, Nat.unpair_pair]

-- Four relations, exactly the existing signature. The first two are padded.
def Z {X : Type} (P : Signature X) (z : X) : Prop := P 0 z z z
def S {X : Type} (P : Signature X) (x y : X) : Prop := P 1 x y y
def B {X : Type} (P : Signature X) (x y z : X) : Prop := P 2 x y z
def E {X : Type} (P : Signature X) (p x y : X) : Prop := P 3 p x y

-- Finite Horn-rule schema for each finite program. Program names are
-- parameters; the recursive definition does not quantify over programs
-- in the object language. The conversion to RFormula comes later.
def Rules {X : Type} (P : Signature X) (name : Program → X) : Program → Prop
  | .zero => ∀ x z, Z P z → E P (name .zero) x z
  | .succ => ∀ x y, S P x y → E P (name .succ) x y
  | .left => ∀ a b i, B P a b i → E P (name .left) i a
  | .right => ∀ a b i, B P a b i → E P (name .right) i b
  | .pair f g => Rules P name f ∧ Rules P name g ∧
      (∀ x y z w, E P (name f) x y → E P (name g) x z → B P y z w →
        E P (name (.pair f g)) x w)
  | .comp f g => Rules P name f ∧ Rules P name g ∧
      (∀ x y z, E P (name g) x y → E P (name f) y z → E P (name (.comp f g)) x z)
  | .prec f g => Rules P name f ∧ Rules P name g ∧
      (∀ a z i y, Z P z → B P a z i → E P (name f) a y → E P (name (.prec f g)) i y) ∧
      (∀ a n ns i j v q r w, S P n ns → B P a n i → B P a ns j →
        E P (name (.prec f g)) i v → B P n v q → B P a q r →
        E P (name g) r w → E P (name (.prec f g)) j w)

-- Standard numeral diagram, a METATHEORETIC condition. It is not a finite
-- object-language formula; a finite relational construction is still needed.
def Diagram {X : Type} (P : Signature X) (ν : Nat → X) : Prop :=
  Z P (ν 0) ∧ (∀ n, S P (ν n) (ν (n+1))) ∧
    (∀ a b, B P (ν a) (ν b) (ν (Nat.pair a b)))

-- Every correct standard computation is forced by the relational rules.
theorem run_forced {X : Type} (P : Signature X) (name : Program → X)
    (ν : Nat → X) (hd : Diagram P ν) (p : Program) (hr : Rules P name p) :
    ∀ n, E P (name p) (ν n) (ν (run p n)) := by
  induction p with
  | zero =>
    intro n
    exact hr (ν n) (ν 0) hd.1
  | succ =>
    intro n
    exact hr (ν n) (ν (n+1)) (hd.2.1 n)
  | left =>
    intro n
    have h := hd.2.2 (Nat.unpair n).1 (Nat.unpair n).2
    rw [Nat.pair_unpair] at h
    exact hr _ _ _ h
  | right =>
    intro n
    have h := hd.2.2 (Nat.unpair n).1 (Nat.unpair n).2
    rw [Nat.pair_unpair] at h
    exact hr _ _ _ h
  | pair f g hf hg =>
    obtain ⟨hrf, hrg, hs⟩ := hr
    intro n
    exact hs _ _ _ _ (hf hrf n) (hg hrg n) (hd.2.2 (run f n) (run g n))
  | comp f g hf hg =>
    obtain ⟨hrf, hrg, hs⟩ := hr
    intro n
    exact hs _ _ _ (hg hrg n) (hf hrf (run g n))
  | prec f g hf hg =>
    obtain ⟨hrf, hrg, hbase, hstep⟩ := hr
    have aux : ∀ a n, E P (name (.prec f g)) (ν (Nat.pair a n))
        (ν (run (.prec f g) (Nat.pair a n))) := by
      intro a n
      induction n with
      | zero =>
        rw [run_prec_zero]
        exact hbase _ _ _ _ hd.1 (hd.2.2 a 0) (hf hrf a)
      | succ n ih =>
        let v := run (.prec f g) (Nat.pair a n)
        rw [run_prec_succ]
        exact hstep (ν a) (ν n) (ν (n+1)) (ν (Nat.pair a n))
          (ν (Nat.pair a (n+1))) (ν v) (ν (Nat.pair n v))
          (ν (Nat.pair a (Nat.pair n v))) _ (hd.2.1 n)
          (hd.2.2 a n) (hd.2.2 a (n+1)) ih (hd.2.2 n v)
          (hd.2.2 a (Nat.pair n v)) (hg hrg (Nat.pair a (Nat.pair n v)))
    intro n
    simpa only [Nat.pair_unpair] using aux (Nat.unpair n).1 (Nat.unpair n).2

-- A canonical model, with numeric and program components kept separate.
abbrev Carrier := Nat × Program

def num (n : Nat) : Carrier := (n, .zero)
def label (p : Program) : Carrier := (0, p)

def canonical : Signature Carrier := fun k x y z =>
  if k = 0 then x.1 = 0
  else if k = 1 then y.1 = x.1 + 1
  else if k = 2 then z.1 = Nat.pair x.1 y.1
  else run x.2 y.1 = z.1

theorem canonical_diagram : Diagram canonical num := by
  exact ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem canonical_exact (p : Program) (n m : Nat) :
    E canonical (label p) (num n) (num m) ↔ run p n = m := by
  rfl

theorem canonical_rules (p : Program) : Rules canonical label p := by
  induction p with
  | zero =>
    intro x z hz
    change z.1 = 0 at hz
    exact hz.symm
  | succ =>
    intro x y h
    change y.1 = x.1 + 1 at h
    exact h.symm
  | left =>
    intro a b i h
    change i.1 = Nat.pair a.1 b.1 at h
    change (Nat.unpair i.1).1 = a.1
    rw [h, Nat.unpair_pair]
  | right =>
    intro a b i h
    change i.1 = Nat.pair a.1 b.1 at h
    change (Nat.unpair i.1).2 = b.1
    rw [h, Nat.unpair_pair]
  | pair f g hf hg =>
    refine ⟨hf, hg, ?_⟩
    intro x y z w hy hz hw
    change run f x.1 = y.1 at hy
    change run g x.1 = z.1 at hz
    change w.1 = Nat.pair y.1 z.1 at hw
    change Nat.pair (run f x.1) (run g x.1) = w.1
    rw [hy, hz, hw]
  | comp f g hf hg =>
    refine ⟨hf, hg, ?_⟩
    intro x y z hy hz
    change run g x.1 = y.1 at hy
    change run f y.1 = z.1 at hz
    change run f (run g x.1) = z.1
    rw [hy, hz]
  | prec f g hf hg =>
    refine ⟨hf, hg, ?_, ?_⟩
    · intro a z i y hz hi hy
      change z.1 = 0 at hz
      change i.1 = Nat.pair a.1 z.1 at hi
      change run f a.1 = y.1 at hy
      change run (.prec f g) i.1 = y.1
      rw [hi, hz, run_prec_zero, hy]
    · intro a n ns i j v q r w hns hi hj hv hq hr hw
      change ns.1 = n.1 + 1 at hns
      change i.1 = Nat.pair a.1 n.1 at hi
      change j.1 = Nat.pair a.1 ns.1 at hj
      change run (.prec f g) i.1 = v.1 at hv
      change q.1 = Nat.pair n.1 v.1 at hq
      change r.1 = Nat.pair a.1 q.1 at hr
      change run g r.1 = w.1 at hw
      change run (.prec f g) j.1 = w.1
      rw [hi] at hv
      rw [hr, hq] at hw
      rw [hj, hns, run_prec_succ, hv]
      exact hw

-- Semantic bridge: standard numeral consequences characterize halting.
-- The quantifiers over Nat and Diagram below are still metatheoretic.
-- This lemma alone does not establish RSat undecidability; see V14.
def StandardConsequence (p : Program) (c : Machine) : Prop :=
  ∃ k m : Nat, m ≠ failure ∧
    ∀ (X : Type) (P : Signature X) (name : Program → X) (ν : Nat → X),
      Diagram P ν → Rules P name p →
      E P (name p) (ν (Nat.pair k (Encodable.encode c))) (ν m)

theorem halting_semantic_bridge (p : Program) (hp : run p = bounded) (c : Machine) :
    Halts c ↔ StandardConsequence p c := by
  rw [halts_iff_bounded]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, bounded (Nat.pair k (Encodable.encode c)), hk, ?_⟩
    intro X P name ν hd hr
    have h := run_forced P name ν hd p hr (Nat.pair k (Encodable.encode c))
    rw [hp] at h
    exact h
  · rintro ⟨k, m, hm, h⟩
    have he := (canonical_exact p _ _).mp
      (h Carrier canonical label num canonical_diagram (canonical_rules p))
    rw [hp] at he
    exact ⟨k, fun hn => hm (he.symm.trans hn)⟩

-- Actual unconditional source result for this semantic intermediate problem.
-- Not a claim about finite RFormula syntax, and not the final OIT theorem.
theorem standard_consequence_undecidable (p : Program) (hp : run p = bounded) :
    ¬ ComputablePred (StandardConsequence p) := by
  intro h
  apply halting_undecidable
  have hred : ManyOneReducible Halts (StandardConsequence p) :=
    ⟨id, Computable.id, halting_semantic_bridge p hp⟩
  exact ComputablePred.computable_of_manyOneReducible hred h

end V11
end OIT

#check OIT.V11.halting_undecidable
#check OIT.V11.bounded_has_program
#check OIT.V11.run_forced
#check OIT.V11.canonical_rules
#check OIT.V11.halting_semantic_bridge
#check OIT.V11.standard_consequence_undecidable
#print axioms OIT.V11.halting_undecidable
#print axioms OIT.V11.prim_bounded
#print axioms OIT.V11.halts_iff_bounded
#print axioms OIT.V11.prim_has_program
#print axioms OIT.V11.bounded_has_program
#print axioms OIT.V11.run_forced
#print axioms OIT.V11.canonical_diagram
#print axioms OIT.V11.canonical_exact
#print axioms OIT.V11.canonical_rules
#print axioms OIT.V11.halting_semantic_bridge
#print axioms OIT.V11.standard_consequence_undecidable

/-! V12: finite first-order numerical diagram and halting bridge.
    No new axioms or admissions. Included in the reported V14 audit.
    V13 constructs the RFormula translation; V14 proves its computability. -/
namespace OIT
namespace V12
open RelationalBridge V11

-- Use the previously unused unpadded part of relation 0 for order.
def L {X : Type} (P : Signature X) (t x y : X) : Prop := P 0 x y t

-- A finite conjunction of first-order conditions, with two parameters.
structure FiniteDiagram {X : Type} (P : Signature X) (z t : X) : Prop where
  zero : Z P z
  succExists : ∀ x, ∃ y, S P x y
  ltStep : ∀ x y, S P x y → L P t x y
  ltExtend : ∀ x y w, L P t x y → S P y w → L P t x w
  ltIrrefl : ∀ x, ¬ L P t x x
  pairZero : B P z z z
  -- End of shell n: (n,n) -> (0,n+1).
  shell : ∀ a a' i i', S P a a' → B P a a i → S P i i' → B P z a' i'
  -- Upper row of shell b: (a,b) -> (a+1,b), if a+1 < b.
  upper : ∀ a a' b i i', S P a a' → L P t a' b → B P a b i →
    S P i i' → B P a' b i'
  -- Turn from (b-1,b) to (b,0).
  turn : ∀ a b i i', S P a b → B P a b i → S P i i' → B P b z i'
  -- Lower column of shell a: (a,b) -> (a,b+1), if b < a.
  lower : ∀ a b b' i i', S P b b' → L P t b a → B P a b i →
    S P i i' → B P a b' i'

theorem order_forced {X : Type} {P : Signature X} {z t : X}
    (h : FiniteDiagram P z t) (ν : Nat → X)
    (hs : ∀ n, S P (ν n) (ν (n+1))) :
    ∀ a b, a < b → L P t (ν a) (ν b) := by
  intro a b
  induction b with
  | zero => intro hab; omega
  | succ b ih =>
    intro hab
    by_cases e : a = b
    · subst a; exact h.ltStep _ _ (hs b)
    · exact h.ltExtend _ _ _ (ih (by omega)) (hs b)

-- Arithmetic identities for the square-shell enumeration of Nat.pair.
theorem pair_shell (a : Nat) : Nat.pair 0 (a+1) = Nat.pair a a + 1 := by
  simp only [Nat.pair, if_pos (show 0 < a+1 by omega), lt_irrefl, if_false]
  ring

theorem pair_upper {a b : Nat} (h : a+1 < b) :
    Nat.pair (a+1) b = Nat.pair a b + 1 := by
  simp [Nat.pair, h, show a < b by omega, Nat.add_assoc]

theorem pair_turn (a : Nat) : Nat.pair (a+1) 0 = Nat.pair a (a+1) + 1 := by
  simp only [Nat.pair, if_neg (show ¬ a+1 < 0 by omega),
    if_pos (show a < a+1 by omega)]
  ring

theorem pair_lower {a b : Nat} (h : b < a) :
    Nat.pair a (b+1) = Nat.pair a b + 1 := by
  simp [Nat.pair, show ¬ a < b+1 by omega, show ¬ a < b by omega, Nat.add_assoc]

theorem pair_forced {X : Type} {P : Signature X} {z t : X}
    (h : FiniteDiagram P z t) (ν : Nat → X) (hz : ν 0 = z)
    (hs : ∀ n, S P (ν n) (ν (n+1))) :
    ∀ a b, B P (ν a) (ν b) (ν (Nat.pair a b)) := by
  have hl := order_forced h ν hs
  have hbox : ∀ n, (∀ a b, a ≤ n → b ≤ n →
      B P (ν a) (ν b) (ν (Nat.pair a b))) := by
    intro n
    induction n with
    | zero =>
      intro a b ha hb
      have ea : a = 0 := by omega
      have eb : b = 0 := by omega
      subst a; subst b
      have e : Nat.pair 0 0 = 0 := by decide
      rw [e, hz]
      exact h.pairZero
    | succ n ih =>
      have hstart : B P (ν 0) (ν (n+1)) (ν (Nat.pair 0 (n+1))) := by
        rw [pair_shell, hz]
        exact h.shell _ _ _ _ (hs n) (ih n n (by omega) (by omega))
          (hs (Nat.pair n n))
      have hup : ∀ a, a < n+1 → B P (ν a) (ν (n+1)) (ν (Nat.pair a (n+1))) := by
        intro a
        induction a with
        | zero => intro _; exact hstart
        | succ a ia =>
          intro ha
          rw [pair_upper ha]
          exact h.upper _ _ _ _ _ (hs a) (hl _ _ ha) (ia (by omega))
            (hs (Nat.pair a (n+1)))
      have hturn : B P (ν (n+1)) (ν 0) (ν (Nat.pair (n+1) 0)) := by
        rw [pair_turn, hz]
        exact h.turn _ _ _ _ (hs n) (hup n (by omega)) (hs (Nat.pair n (n+1)))
      have hlo : ∀ b, b ≤ n+1 → B P (ν (n+1)) (ν b) (ν (Nat.pair (n+1) b)) := by
        intro b
        induction b with
        | zero => intro _; exact hturn
        | succ b ib =>
          intro hb
          have ht : b < n+1 := by omega
          rw [pair_lower ht]
          exact h.lower _ _ _ _ _ (hs b) (hl _ _ ht) (ib (by omega))
            (hs (Nat.pair (n+1) b))
      intro a b ha hb
      by_cases ea : a = n+1
      · subst a; exact hlo b hb
      · by_cases eb : b = n+1
        · subst b; exact hup a (by omega)
        · exact ih a b (by omega) (by omega)
  intro a b
  exact hbox (max a b) a b (le_max_left _ _) (le_max_right _ _)

-- Construct a standard chain inside ANY model satisfying the finite rules.
noncomputable def nextPoint {X : Type} {P : Signature X} {z t : X}
    (h : FiniteDiagram P z t) (x : X) : X := Classical.choose (h.succExists x)

noncomputable def numeralChain {X : Type} {P : Signature X} {z t : X}
    (h : FiniteDiagram P z t) : Nat → X
  | 0 => z
  | n+1 => nextPoint h (numeralChain h n)

theorem chain_step {X : Type} {P : Signature X} {z t : X}
    (h : FiniteDiagram P z t) (n : Nat) :
    S P (numeralChain h n) (numeralChain h (n+1)) := by
  exact Classical.choose_spec (h.succExists (numeralChain h n))

theorem finite_forces_diagram {X : Type} {P : Signature X} {z t : X}
    (h : FiniteDiagram P z t) : Diagram P (numeralChain h) := by
  exact ⟨h.zero, chain_step h, pair_forced h _ rfl (chain_step h)⟩

-- Each concrete numeral is expressible by a finite existential S-chain.
def Numeral {X : Type} (P : Signature X) (z : X) : Nat → X → Prop
  | 0, x => x = z
  | n+1, x => ∃ y, Numeral P z n y ∧ S P y x

theorem chain_numeral {X : Type} {P : Signature X} {z t : X}
    (h : FiniteDiagram P z t) (n : Nat) : Numeral P z n (numeralChain h n) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨_, ih, chain_step h n⟩

-- No successful standard or nonstandard computation is permitted.
-- This is finite FO for fixed c, p (Rules p is a finite recursive schema).
def NoSuccess {X : Type} (P : Signature X) (z t p : X) (c : Machine) : Prop :=
  ∀ input fail k i m, Numeral P z (Encodable.encode c) input →
    Numeral P z failure fail → B P k input i → E P p i m →
    ¬ L P t m fail ∧ ¬ L P t fail m

theorem halts_excludes_finite_model (p : Program) (hp : run p = bounded)
    (c : Machine) (hc : Halts c) {X : Type} (P : Signature X) (z t : X)
    (name : Program → X) (hd : FiniteDiagram P z t) (hr : Rules P name p) :
    ¬ NoSuccess P z t (name p) c := by
  intro hn
  obtain ⟨k, hk⟩ := (halts_iff_bounded c).mp hc
  let ν := numeralChain hd
  let i := Nat.pair k (Encodable.encode c)
  let m := bounded i
  have he := run_forced P name ν (finite_forces_diagram hd) p hr i
  rw [hp] at he
  have hno := hn (ν (Encodable.encode c)) (ν failure) (ν k) (ν i) (ν m)
    (chain_numeral hd _) (chain_numeral hd _)
    ((finite_forces_diagram hd).2.2 k (Encodable.encode c)) he
  have hl := order_forced hd ν (chain_step hd)
  have hm : m ≠ failure := hk
  by_cases hlt : m < failure
  · exact hno.1 (hl _ _ hlt)
  · exact hno.2 (hl _ _ (by omega))

end V12
end OIT

#check OIT.V12.pair_forced
#check OIT.V12.finite_forces_diagram
#check OIT.V12.halts_excludes_finite_model
#print axioms OIT.V12.pair_forced
#print axioms OIT.V12.finite_forces_diagram
#print axioms OIT.V12.halts_excludes_finite_model

namespace OIT
namespace V12
open RelationalBridge V11

-- A concrete expansion of the old canonical model. The order tag has
-- nonzero numeric component, so the padded zero predicate is unchanged.
def orderTag : Carrier := (1, .succ)

noncomputable def canonical12 : Signature Carrier := by
  classical
  exact fun k x y z =>
    if k = 0 then (if z = orderTag then x.1 < y.1 else x.1 = 0)
    else canonical k x y z

theorem cL (x y : Carrier) : L canonical12 orderTag x y ↔ x.1 < y.1 := by
  simp [L, canonical12]

theorem cZ (x : Carrier) : Z canonical12 x ↔ x.1 = 0 := by
  by_cases h : x = orderTag
  · subst x; simp [Z, canonical12, orderTag]
  · simp [Z, canonical12, h]

theorem cS (x y : Carrier) : S canonical12 x y ↔ y.1 = x.1+1 := by
  rfl

theorem cB (x y z : Carrier) : B canonical12 x y z ↔ z.1 = Nat.pair x.1 y.1 := by
  rfl

theorem cE (p x y : Carrier) : E canonical12 p x y ↔ run p.2 x.1 = y.1 := by
  rfl

theorem canonical12_diagram : FiniteDiagram canonical12 (num 0) orderTag := by
  constructor
  · exact (cZ _).mpr rfl
  · intro x; exact ⟨num (x.1+1), (cS _ _).mpr rfl⟩
  · intro x y h
    apply (cL _ _).mpr
    have e := (cS _ _).mp h
    omega
  · intro x y w h₁ h₂
    apply (cL _ _).mpr
    have e₁ := (cL _ _).mp h₁
    have e₂ := (cS _ _).mp h₂
    omega
  · intro x h
    exact (Nat.lt_irrefl _) ((cL _ _).mp h)
  · exact (cB _ _ _).mpr (by decide)
  · intro a a' i i' ha hi hj
    apply (cB _ _ _).mpr
    rw [(cS _ _).mp ha, (cS _ _).mp hj, (cB _ _ _).mp hi]
    exact (pair_shell a.1).symm
  · intro a a' b i i' ha hab hi hj
    apply (cB _ _ _).mpr
    have e := (cS _ _).mp ha
    have hlt := (cL _ _).mp hab
    rw [e, (cS _ _).mp hj, (cB _ _ _).mp hi]
    exact (pair_upper (show a.1+1 < b.1 by omega)).symm
  · intro a b i i' ha hi hj
    apply (cB _ _ _).mpr
    rw [(cS _ _).mp hj, (cB _ _ _).mp hi, (cS _ _).mp ha]
    exact (pair_turn a.1).symm
  · intro a b b' i i' hb hab hi hj
    apply (cB _ _ _).mpr
    rw [(cS _ _).mp hb, (cS _ _).mp hj, (cB _ _ _).mp hi]
    exact (pair_lower ((cL _ _).mp hab)).symm

-- All old Horn rules are preserved because their four padded predicates
-- retain exactly their previous interpretations.
theorem canonical12_rules (p : Program) : Rules canonical12 label p := by
  have hz : ∀ x : Carrier, Z canonical12 x ↔ Z canonical x := fun x => cZ x
  have hs : ∀ x y : Carrier, S canonical12 x y ↔ S canonical x y := fun _ _ => Iff.rfl
  have hb : ∀ x y z : Carrier, B canonical12 x y z ↔ B canonical x y z := fun _ _ _ => Iff.rfl
  have he : ∀ p x y : Carrier, E canonical12 p x y ↔ E canonical p x y := fun _ _ _ => Iff.rfl
  have eqRules : ∀ q : Program, Rules canonical12 label q ↔ Rules canonical label q := by
    intro q
    induction q <;> simp only [Rules, hz, hs, hb, he, *]
  exact (eqRules p).mpr (canonical_rules p)

theorem canonical_numeral (n : Nat) (x : Carrier) :
    Numeral canonical12 (num 0) n x → x.1 = n := by
  induction n generalizing x with
  | zero => intro h; change x = num 0 at h; exact congrArg Prod.fst h
  | succ n ih =>
    rintro ⟨y, hy, hs⟩
    have h₁ := ih y hy
    have h₂ := (cS _ _).mp hs
    omega

theorem nonhalting_canonical (p : Program) (hp : run p = bounded)
    (c : Machine) (hc : ¬ Halts c) : NoSuccess canonical12 (num 0) orderTag (label p) c := by
  intro input fail k i m hi hf hb he
  have hinput := canonical_numeral _ _ hi
  have hfail := canonical_numeral _ _ hf
  have hpair := (cB _ _ _).mp hb
  have hrun := (cE _ _ _).mp he
  change run p i.1 = m.1 at hrun
  rw [hp, hpair, hinput] at hrun
  have hbounded : bounded (Nat.pair k.1 (Encodable.encode c)) = failure := by
    by_contra hne
    exact hc ((halts_iff_bounded c).mpr ⟨k.1, hne⟩)
  rw [hbounded] at hrun
  constructor <;> intro hlt
  · have h := (cL _ _).mp hlt; omega
  · have h := (cL _ _).mp hlt; omega

-- This is a FINITE-schema semantic result. Program names are still
-- metalevel assignments; only finitely many of their values occur in Rules.
-- The RFormula compiler is proved correct in V13 and computable in V14.
def FiniteModel (p : Program) (c : Machine) : Prop :=
  ∃ (X : Type) (P : Signature X) (z t : X) (name : Program → X),
    FiniteDiagram P z t ∧ Rules P name p ∧ NoSuccess P z t (name p) c

theorem finite_semantic_bridge (p : Program) (hp : run p = bounded) (c : Machine) :
    Halts c ↔ ¬ FiniteModel p c := by
  constructor
  · intro hc
    rintro ⟨X, P, z, t, name, hd, hr, hn⟩
    exact halts_excludes_finite_model p hp c hc P z t name hd hr hn
  · intro h
    by_contra hc
    exact h ⟨Carrier, canonical12, num 0, orderTag, label,
      canonical12_diagram, canonical12_rules p, nonhalting_canonical p hp c hc⟩

end V12
end OIT

#check OIT.V12.finite_semantic_bridge
#print axioms OIT.V12.canonical12_diagram
#print axioms OIT.V12.canonical12_rules
#print axioms OIT.V12.nonhalting_canonical
#print axioms OIT.V12.finite_semantic_bridge

/-! V13: explicit first-order syntax for the V12 bridge.
    Included in the reported V14 audit; no additional axioms or admissions.
    Computability of the machine-to-formula map is proved in V14. -/
namespace OIT
namespace V13
open DyadicV4 RelationalBridge V11 V12

def rnot (f : RFormula) : RFormula := .imp f .bot
def rand (f g : RFormula) : RFormula := rnot (.imp f (rnot g))
def rex (f : RFormula) : RFormula := rnot (.all (rnot f))

theorem eval_not {X : Type} (P : Signature X) (ρ : Nat → X) (f : RFormula) :
    REval P ρ (rnot f) ↔ ¬ REval P ρ f := Iff.rfl

theorem eval_and {X : Type} (P : Signature X) (ρ : Nat → X) (f g : RFormula) :
    REval P ρ (rand f g) ↔ REval P ρ f ∧ REval P ρ g := by
  classical
  change (¬ (REval P ρ f → ¬ REval P ρ g)) ↔ _
  tauto

theorem eval_ex {X : Type} (P : Signature X) (ρ : Nat → X) (f : RFormula) :
    REval P ρ (rex f) ↔ ∃ x, REval P (push x ρ) f := by
  classical
  change (¬ ∀ x, ¬ REval P (push x ρ) f) ↔ _
  constructor
  · intro h
    by_contra hn
    exact h (fun x hx => hn ⟨x, hx⟩)
  · rintro ⟨x, hx⟩ h
    exact h x hx

-- Numeral formulas use existential predecessor chains, with explicit shifts.
def numF : Nat → Nat → Nat → RFormula
  | 0, z, x => .equal x z
  | n+1, z, x => rex (rand (numF n (z+1) 0) (.rel 1 0 (x+1) (x+1)))

theorem num_correct {X : Type} (P : Signature X) (n : Nat) :
    ∀ (ρ : Nat → X) (z x : Nat),
      REval P ρ (numF n z x) ↔ Numeral P (ρ z) n (ρ x) := by
  induction n with
  | zero => intro ρ z x; rfl
  | succ n ih =>
    intro ρ z x
    simp only [numF, eval_ex, eval_and, ih, REval, push, Numeral, S]

-- Free variable 0 names zero; free variable 1 names the order tag.
def diagramF : RFormula :=
  (rand (.rel 0 0 0 0) (rand (.all (rex (.rel 1 1 0 0))) (rand (.all (.all (.imp (.rel 1 1 0 0) (.rel 0 1 0
    (Nat.succ (Nat.succ 1)))))) (rand (.all (.all (.all (.imp (.rel 0 2 1 (Nat.succ (Nat.succ (Nat.succ 1))))
    (.imp (.rel 1 1 0 0) (.rel 0 2 0 (Nat.succ (Nat.succ (Nat.succ 1))))))))) (rand (.all (rnot (.rel 0 0 0
    (Nat.succ 1)))) (rand (.rel 2 0 0 0) (rand (.all (.all (.all (.all (.imp (.rel 1 3 2 2) (.imp (.rel 2 3 3
    1) (.imp (.rel 1 1 0 0) (.rel 2 (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))) 2 0)))))))) (rand (.all
    (.all (.all (.all (.all (.imp (.rel 1 4 3 3) (.imp (.rel 0 3 2 (Nat.succ (Nat.succ (Nat.succ (Nat.succ
    (Nat.succ 1)))))) (.imp (.rel 2 4 2 1) (.imp (.rel 1 1 0 0) (.rel 2 3 2 0)))))))))) (rand (.all (.all
    (.all (.all (.imp (.rel 1 3 2 2) (.imp (.rel 2 3 2 1) (.imp (.rel 1 1 0 0) (.rel 2 2 (Nat.succ (Nat.succ
    (Nat.succ (Nat.succ 0)))) 0)))))))) (.all (.all (.all (.all (.all (.imp (.rel 1 3 2 2) (.imp (.rel 0 3 4
    (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 1)))))) (.imp (.rel 2 4 3 1) (.imp (.rel 1 1 0 0) (.rel
    2 4 2 0)))))))))))))))))))

theorem diagram_correct {X : Type} (P : Signature X) (ρ : Nat → X) :
    REval P ρ diagramF ↔ FiniteDiagram P (ρ 0) (ρ 1) := by
  simp only [diagramF, eval_and, eval_ex, eval_not, REval, push]
  constructor
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
    exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
  · intro h
    exact ⟨h.zero,h.succExists,h.ltStep,h.ltExtend,h.ltIrrefl,h.pairZero,
      h.shell,h.upper,h.turn,h.lower⟩

-- The index assignment is a parameter. Each program name is at idx p + 2.
def rulesF (idx : Program → Nat) : Program → RFormula
  | .zero => (.all (.all (.imp (.rel 0 0 0 0) (.rel 3 (Nat.succ (Nat.succ (idx .zero + 2))) 1 0))))
  | .succ => (.all (.all (.imp (.rel 1 1 0 0) (.rel 3 (Nat.succ (Nat.succ (idx .succ + 2))) 1 0))))
  | .left => (.all (.all (.all (.imp (.rel 2 2 1 0) (.rel 3 (Nat.succ (Nat.succ (Nat.succ (idx .left + 2)))) 0 2)))))
  | .right => (.all (.all (.all (.imp (.rel 2 2 1 0) (.rel 3 (Nat.succ (Nat.succ (Nat.succ (idx .right + 2)))) 0 1)))))
  | .pair f g => rand (rulesF idx f) (rand (rulesF idx g) (.all (.all (.all (.all (.imp (.rel 3 (Nat.succ
    (Nat.succ (Nat.succ (Nat.succ (idx f + 2))))) 3 2) (.imp (.rel 3 (Nat.succ (Nat.succ (Nat.succ (Nat.succ
    (idx g + 2))))) 3 1) (.imp (.rel 2 2 1 0) (.rel 3 (Nat.succ (Nat.succ (Nat.succ (Nat.succ (idx (.pair f g)
    + 2))))) 3 0)))))))))
  | .comp f g => rand (rulesF idx f) (rand (rulesF idx g) (.all (.all (.all (.imp (.rel 3 (Nat.succ (Nat.succ
    (Nat.succ (idx g + 2)))) 2 1) (.imp (.rel 3 (Nat.succ (Nat.succ (Nat.succ (idx f + 2)))) 1 0) (.rel 3
    (Nat.succ (Nat.succ (Nat.succ (idx (.comp f g) + 2)))) 2 0)))))))
  | .prec f g => rand (rulesF idx f) (rand (rulesF idx g) (rand (.all (.all (.all (.all (.imp (.rel 0 2 2 2)
    (.imp (.rel 2 3 2 1) (.imp (.rel 3 (Nat.succ (Nat.succ (Nat.succ (Nat.succ (idx f + 2))))) 3 0) (.rel 3
    (Nat.succ (Nat.succ (Nat.succ (Nat.succ (idx (.prec f g) + 2))))) 1 0)))))))) (.all (.all (.all (.all
    (.all (.all (.all (.all (.all (.imp (.rel 1 7 6 6) (.imp (.rel 2 8 7 5) (.imp (.rel 2 8 6 4) (.imp (.rel 3
    (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (idx (.prec f g)
    + 2)))))))))) 5 3) (.imp (.rel 2 7 3 2) (.imp (.rel 2 8 2 1) (.imp (.rel 3 (Nat.succ (Nat.succ (Nat.succ
    (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (idx g + 2)))))))))) 1 0) (.rel 3 (Nat.succ
    (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (idx (.prec f g) +
    2)))))))))) 4 0)))))))))))))))))))

theorem rules_correct {X : Type} (P : Signature X) (ρ : Nat → X)
    (idx : Program → Nat) (p : Program) :
    REval P ρ (rulesF idx p) ↔ Rules P (fun q => ρ (idx q + 2)) p := by
  induction p <;> simp only [rulesF, eval_and, REval, push, Rules, Z, S, B, E, *]

def noSuccessF (idx : Program → Nat) (p : Program) (c : Machine) : RFormula :=
  (.all (.all (.all (.all (.all (.imp (numF (Encodable.encode c) (Nat.succ (Nat.succ (Nat.succ (Nat.succ
    (Nat.succ 0))))) 4) (.imp (numF failure (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))) 3) (.imp
    (.rel 2 2 4 1) (.imp (.rel 3 (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (idx p + 2)))))) 1 0) (rand
    (rnot (.rel 0 0 3 (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 1))))))) (rnot (.rel 0 3 0 (Nat.succ
    (Nat.succ (Nat.succ (Nat.succ (Nat.succ 1)))))))))))))))))

theorem noSuccess_correct {X : Type} (P : Signature X) (ρ : Nat → X)
    (idx : Program → Nat) (p : Program) (c : Machine) :
    REval P ρ (noSuccessF idx p c) ↔
      NoSuccess P (ρ 0) (ρ 1) (ρ (idx p + 2)) c := by
  simp only [noSuccessF, eval_and, eval_not, REval, num_correct, push, NoSuccess, B, E, L]

-- An explicit injective numerical naming of the seven program constructors.
def programCode : Program → Nat
  | .zero => Nat.pair 0 0
  | .succ => Nat.pair 1 0
  | .left => Nat.pair 2 0
  | .right => Nat.pair 3 0
  | .pair f g => Nat.pair 4 (Nat.pair (programCode f) (programCode g))
  | .comp f g => Nat.pair 5 (Nat.pair (programCode f) (programCode g))
  | .prec f g => Nat.pair 6 (Nat.pair (programCode f) (programCode g))

theorem pair_eq_iff (a b c d : Nat) : Nat.pair a b = Nat.pair c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have e := congrArg Nat.unpair h
    rw [Nat.unpair_pair, Nat.unpair_pair] at e
    exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
  · rintro ⟨rfl, rfl⟩; rfl

theorem programCode_injective : Function.Injective programCode := by
  intro p
  induction p with
  | zero => intro q h; cases q <;> simp_all [programCode, pair_eq_iff]
  | succ => intro q h; cases q <;> simp_all [programCode, pair_eq_iff]
  | left => intro q h; cases q <;> simp_all [programCode, pair_eq_iff]
  | right => intro q h; cases q <;> simp_all [programCode, pair_eq_iff]
  | pair f g hf hg =>
    intro q h
    cases q <;> simp [programCode, pair_eq_iff] at h
    obtain ⟨h1,h2⟩ := h
    have ef := @hf _ h1
    have eg := @hg _ h2
    rw [ef, eg]
  | comp f g hf hg =>
    intro q h
    cases q <;> simp [programCode, pair_eq_iff] at h
    obtain ⟨h1,h2⟩ := h
    have ef := @hf _ h1
    have eg := @hg _ h2
    rw [ef, eg]
  | prec f g hf hg =>
    intro q h
    cases q <;> simp [programCode, pair_eq_iff] at h
    obtain ⟨h1,h2⟩ := h
    have ef := @hf _ h1
    have eg := @hg _ h2
    rw [ef, eg]

-- Extend the two reserved parameters and the program-name assignment
-- to an ordinary first-order variable assignment.
noncomputable def assignment {X : Type} (z t : X) (name : Program → X) : Nat → X
  | 0 => z
  | 1 => t
  | n+2 => by
    classical
    exact if h : ∃ p, programCode p = n then name (Classical.choose h) else z

theorem assignment_name {X : Type} (z t : X) (name : Program → X) (p : Program) :
    assignment z t name (programCode p + 2) = name p := by
  classical
  have h : ∃ q, programCode q = programCode p := ⟨p, rfl⟩
  change (if h : ∃ q, programCode q = programCode p then name (Classical.choose h) else z) = name p
  rw [dif_pos h]
  exact congrArg name (programCode_injective (Classical.choose_spec h))

def machineF (p : Program) (c : Machine) : RFormula :=
  rand diagramF (rand (rulesF programCode p) (noSuccessF programCode p c))

theorem formula_model_iff (p : Program) (c : Machine) :
    RSat (machineF p c) ↔ FiniteModel p c := by
  constructor
  · rintro ⟨X,P,ρ,h⟩
    change REval P ρ (rand diagramF (rand (rulesF programCode p) (noSuccessF programCode p c))) at h
    have he := (eval_and P ρ _ _).mp h
    have hh := (eval_and P ρ _ _).mp he.2
    exact ⟨X,P,ρ 0,ρ 1,fun q => ρ (programCode q + 2),
      (diagram_correct P ρ).mp he.1,
      (rules_correct P ρ programCode p).mp hh.1,
      (noSuccess_correct P ρ programCode p c).mp hh.2⟩
  · rintro ⟨X,P,z,t,name,hd,hr,hn⟩
    let ρ := assignment z t name
    have hname : (fun q => ρ (programCode q + 2)) = name := by
      funext q; exact assignment_name z t name q
    refine ⟨X,P,ρ,?_⟩
    change REval P ρ (rand diagramF (rand (rulesF programCode p) (noSuccessF programCode p c)))
    apply (eval_and P ρ _ _).mpr
    refine ⟨(diagram_correct P ρ).mpr hd, ?_⟩
    apply (eval_and P ρ _ _).mpr
    constructor
    · apply (rules_correct P ρ programCode p).mpr
      rw [hname]; exact hr
    · apply (noSuccess_correct P ρ programCode p c).mpr
      have he := assignment_name z t name p
      change NoSuccess P z t (assignment z t name (programCode p + 2)) c
      rw [he]
      exact hn

theorem halting_formula_bridge (p : Program) (hp : run p = bounded) (c : Machine) :
    Halts c ↔ ¬ RSat (machineF p c) := by
  rw [formula_model_iff, ← finite_semantic_bridge p hp c]

end V13
end OIT

#check OIT.V13.diagram_correct
#check OIT.V13.rules_correct
#check OIT.V13.noSuccess_correct
#check OIT.V13.formula_model_iff
#check OIT.V13.halting_formula_bridge
#print axioms OIT.V13.num_correct
#print axioms OIT.V13.diagram_correct
#print axioms OIT.V13.rules_correct
#print axioms OIT.V13.noSuccess_correct
#print axioms OIT.V13.programCode_injective
#print axioms OIT.V13.assignment_name
#print axioms OIT.V13.formula_model_iff
#print axioms OIT.V13.halting_formula_bridge

/-! V14: effective machine-to-formula reduction and unconditional
    undecidability. The fixed program witnessing V11.bounded_has_program is
    selected in the proof, never by a machine-dependent search. -/
namespace OIT
namespace V14
open RelationalBridge V11 V13

-- Transport the already verified primitive-recursive formula constructors
-- through the bijective relational syntax coding.
theorem prim_req : Primrec₂ RFormula.equal := by
  exact (RelationalComputability.prim_unpackR.comp₂ V8.prim_equal).of_eq
    (fun a b => rfl)

theorem prim_rimp : Primrec₂ RFormula.imp := by
  exact (RelationalComputability.prim_unpackR.comp₂
    (V8.prim_imp.comp₂
      (RelationalComputability.prim_packR.comp₂ Primrec₂.left)
      (RelationalComputability.prim_packR.comp₂ Primrec₂.right))).of_eq
    (fun f g => by simp [RelationalComputability.unpackR,
      RelationalComputability.unpackR_packR])

theorem prim_rall : Primrec RFormula.all := by
  exact (RelationalComputability.prim_unpackR.comp
    (V8.prim_all.comp RelationalComputability.prim_packR)).of_eq
    (fun f => by simp [RelationalComputability.unpackR,
      RelationalComputability.unpackR_packR])

theorem prim_rnot : Primrec rnot :=
  prim_rimp.comp Primrec.id (Primrec.const RFormula.bot)

theorem prim_rand : Primrec₂ rand :=
  prim_rnot.comp₂ (prim_rimp.comp₂ Primrec₂.left (prim_rnot.comp₂ Primrec₂.right))

theorem prim_rex : Primrec rex :=
  prim_rnot.comp (prim_rall.comp prim_rnot)

-- Every inner predecessor step uses exactly the same fixed atomic formula.
def wrap (x : Nat) (f : RFormula) : RFormula :=
  rex (rand f (.rel 1 0 (x+1) (x+1)))

theorem prim_wrap (x : Nat) : Primrec (wrap x) :=
  prim_rex.comp (prim_rand.comp Primrec.id (Primrec.const _))

-- For a numeral of length n the innermost zero index is z+n. Build the
-- inner equality first, then add n identical quantifier/edge wrappers.
def numLoop (b n : Nat) : RFormula :=
  Nat.rec (.equal 0 b) (fun _ f => wrap 0 f) n

theorem prim_numLoop : Primrec₂ numLoop := by
  have hbase : Primrec (fun b : Nat => RFormula.equal 0 b) :=
    prim_req.comp (Primrec.const 0) Primrec.id
  have hstep : Primrec₂ (fun (_ : Nat) (q : Nat × RFormula) => wrap 0 q.2) :=
    (prim_wrap 0).comp₂ (Primrec.snd.comp₂ Primrec₂.right)
  exact Primrec.nat_rec hbase hstep

theorem numLoop_correct (n z : Nat) : numLoop (z+n) n = numF n z 0 := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    change wrap 0 (numLoop (z+(n+1)) n) = wrap 0 (numF n (z+1) 0)
    rw [show z+(n+1) = (z+1)+n by omega, ih (z+1)]

-- At the outermost layer x need not be zero. This is the only special
-- case, and the fixed indices z,x do not depend on the machine.
theorem prim_numF (z x : Nat) : Primrec (fun n : Nat => numF n z x) := by
  have hstep : Primrec₂ (fun n (_ : RFormula) => wrap x (numLoop (z+1+n) n)) :=
    (prim_wrap x).comp₂ (prim_numLoop.comp₂
      (Primrec.nat_add.comp₂ (Primrec₂.const (z+1)) Primrec₂.left) Primrec₂.left)
  have h := Primrec.nat_rec₁ (RFormula.equal x z) hstep
  apply h.of_eq
  intro n
  cases n with
  | zero => rfl
  | succ n =>
    change wrap x (numLoop (z+1+n) n) = wrap x (numF n (z+1) 0)
    rw [numLoop_correct]

-- For fixed p all program rules, indices, and the failure numeral are
-- constants. Only the machine-code numeral varies.
theorem prim_noSuccessF (p : Program) : Primrec (noSuccessF programCode p) := by
  unfold noSuccessF
  exact prim_rall.comp (prim_rall.comp (prim_rall.comp (prim_rall.comp
    (prim_rall.comp (prim_rimp.comp
      ((prim_numF 5 4).comp Primrec.encode) (Primrec.const _))))))

theorem prim_machineF (p : Program) : Primrec (machineF p) := by
  unfold machineF
  exact prim_rand.comp (Primrec.const diagramF)
    (prim_rand.comp (Primrec.const (rulesF programCode p)) (prim_noSuccessF p))

theorem computable_machineF (p : Program) : Computable (machineF p) :=
  (prim_machineF p).to_comp

-- No assumed source undecidability: use the verified V11 halting theorem
-- and the existence of a fixed program implementing bounded evaluation.
theorem relational_sat_undecidable : ¬ ComputablePred RSat := by
  intro hs
  obtain ⟨p, hp⟩ := bounded_has_program
  have hred : ManyOneReducible Halts (fun f : RFormula => ¬ RSat f) :=
    ⟨machineF p, computable_machineF p, halting_formula_bridge p hp⟩
  exact halting_undecidable
    (ComputablePred.computable_of_manyOneReducible hred hs.not)

theorem graph_sat_undecidable : ¬ ComputablePred DyadicV4.GraphSat := by
  intro hs
  exact relational_sat_undecidable
    (ComputablePred.computable_of_manyOneReducible
      RelationalComputability.relational_many_one_graph hs)

theorem oit_sat_undecidable : ¬ ComputablePred V6.OITSat :=
  RelationalComputability.oit_sat_undecidable relational_sat_undecidable

theorem oit_valid_undecidable : ¬ ComputablePred V7.OITValid :=
  RelationalComputability.oit_consequence_undecidable relational_sat_undecidable

end V14
end OIT

#check OIT.V14.computable_machineF
#check OIT.V14.relational_sat_undecidable
#check OIT.V14.graph_sat_undecidable
#check OIT.V14.oit_sat_undecidable
#check OIT.V14.oit_valid_undecidable
#print axioms OIT.V14.prim_req
#print axioms OIT.V14.prim_rimp
#print axioms OIT.V14.prim_rall
#print axioms OIT.V14.prim_numLoop
#print axioms OIT.V14.numLoop_correct
#print axioms OIT.V14.prim_numF
#print axioms OIT.V14.prim_noSuccessF
#print axioms OIT.V14.prim_machineF
#print axioms OIT.V14.computable_machineF
#print axioms OIT.V14.relational_sat_undecidable
#print axioms OIT.V14.graph_sat_undecidable
#print axioms OIT.V14.oit_sat_undecidable
#print axioms OIT.V14.oit_valid_undecidable


-- Audit-only addition: report the Lean compiler version.
#eval Lean.versionString

/-! Independent OIT application: mereological simplicity of a unique source.
   Candidate extension; not compiled by the preparer. No existing declarations changed.
   P is strict proper parthood, not an account of every Thomistic composition. -/
namespace OIT
namespace SimplicityTest

def Root (m : Model) (x : m.D) : Prop := m.sphere x ∧ ¬ Derived m x

def Simple (m : Model) (P : m.D → m.D → Prop) (x : m.D) : Prop :=
  ¬ ∃ y, P y x

def StrictParts (m : Model) (P : m.D → m.D → Prop) : Prop :=
  (∀ x, ¬ P x x) ∧ (∀ x y z, P x y → P y z → P x z)

def UniqueGlobal (m : Model) : Prop :=
  ∃ s, Root m s ∧ ∀ x, x = s ∨ m.R s x

def StrongBase (m : Model) (P : m.D → m.D → Prop) : Prop :=
  Basis m ∧ BridgeOmega m ∧ UniqueGlobal m ∧ StrictParts m P

def Target (m : Model) (P : m.D → m.D → Prop) : Prop :=
  ∃ s, Root m s ∧ Simple m P s

abbrev star : Model where
  D := Fin 3
  R := fun u v => u = 0 ∧ v ≠ 0
  sphere := fun _ => True
  marker := fun v => v ≠ 0

def compositeParts (u v : Fin 3) : Prop := u ≠ 0 ∧ v = 0

def emptyParts (_ _ : Fin 3) : Prop := False

theorem star_basis : Basis star := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro v h
    exact h.2 h.1
  · intro u v w huv hvw
    exact (huv.2 hvw.1).elim
  · intro u v h
    exact ⟨True.intro, True.intro⟩
  · exact ⟨0, True.intro⟩
  · exact ⟨1, by decide⟩
  · intro v hv
    exact ⟨0, rfl, hv⟩

theorem star_root_zero : Root star 0 := by
  refine ⟨True.intro, ?_⟩
  rintro ⟨u, hu⟩
  exact hu.2 rfl

theorem star_root_unique (x : Fin 3) : Root star x ↔ x = 0 := by
  constructor
  · intro h
    by_contra hn
    exact h.2 ⟨0, rfl, hn⟩
  · intro h
    subst x
    exact star_root_zero

theorem star_global : UniqueGlobal star := by
  refine ⟨0, star_root_zero, ?_⟩
  intro x
  by_cases h : x = 0
  · exact Or.inl h
  · exact Or.inr ⟨rfl, h⟩

theorem global_implies_coverage (m : Model) (h : UniqueGlobal m) : BridgeOmega m := by
  obtain ⟨s, hs, hall⟩ := h
  intro x hx
  refine ⟨s, hs.1, hs.2, ?_⟩
  rcases hall x with he | hr
  · exact Or.inl he.symm
  · exact Or.inr hr

theorem global_root_unique (m : Model) (h : UniqueGlobal m) :
    ∃ s, Root m s ∧ ∀ x, Root m x → x = s := by
  obtain ⟨s, hs, hall⟩ := h
  refine ⟨s, hs, ?_⟩
  intro x hx
  rcases hall x with he | hr
  · exact he
  · exact (hx.2 ⟨s, hr⟩).elim

theorem composite_strict : StrictParts star compositeParts := by
  constructor
  · intro x h
    exact h.1 h.2
  · intro x y z hxy hyz
    exact (hyz.1 hxy.2).elim

theorem empty_strict : StrictParts star emptyParts := by
  constructor
  · intro x h
    exact h
  · intro x y z hxy hyz
    exact hxy.elim

theorem composite_base : StrongBase star compositeParts :=
  ⟨star_basis, global_implies_coverage star star_global, star_global, composite_strict⟩

theorem empty_base : StrongBase star emptyParts :=
  ⟨star_basis, global_implies_coverage star star_global, star_global, empty_strict⟩

theorem root_two_parts : ∃ a b : star.D, a ≠ b ∧ compositeParts a 0 ∧ compositeParts b 0 := by
  exact ⟨1, 2, by decide, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩

theorem composite_no_target : ¬ Target star compositeParts := by
  rintro ⟨s, hs, hn⟩
  have h0 := (star_root_unique s).mp hs
  subst s
  exact hn ⟨1, by decide, rfl⟩

theorem empty_target : Target star emptyParts := by
  refine ⟨0, star_root_zero, ?_⟩
  rintro ⟨x, hx⟩
  exact hx

theorem simplicity_independent :
    (¬ ∀ (m : Model) (P : m.D → m.D → Prop), StrongBase m P → Target m P) ∧
    (¬ ∀ (m : Model) (P : m.D → m.D → Prop), StrongBase m P → ¬ Target m P) := by
  constructor
  · intro h
    exact composite_no_target (h star compositeParts composite_base)
  · intro h
    exact h star emptyParts empty_base empty_target

-- A pointwise transfer suffices; a weaker bridge is enough as well.
def PartTransfer (m : Model) (P : m.D → m.D → Prop) : Prop :=
  ∀ x y, P x y → m.R x y

def WeakBridge (m : Model) (P : m.D → m.D → Prop) : Prop :=
  ∀ x, m.sphere x → (∃ y, P y x) → Derived m x

theorem transfer_implies_weak (m : Model) (P : m.D → m.D → Prop)
    (h : PartTransfer m P) : WeakBridge m P := by
  intro x hx he
  obtain ⟨y, hy⟩ := he
  exact ⟨y, h y x hy⟩

theorem weak_bridge_simple (m : Model) (P : m.D → m.D → Prop)
    (h : WeakBridge m P) : ∀ x, Root m x → Simple m P x := by
  intro x hx hp
  exact hx.2 (h x hx.1 hp)

theorem weak_bridge_iff (m : Model) (P : m.D → m.D → Prop) :
    WeakBridge m P ↔ ∀ x, Root m x → Simple m P x := by
  classical
  constructor
  · exact weak_bridge_simple m P
  · intro h x hx hp
    by_contra hn
    exact h x ⟨hx, hn⟩ hp

theorem weak_bridge_target (m : Model) (P : m.D → m.D → Prop)
    (h : WeakBridge m P) (ho : Omega m) : Target m P := by
  obtain ⟨s, hs, hn⟩ := ho
  exact ⟨s, ⟨hs, hn⟩, weak_bridge_simple m P h s ⟨hs, hn⟩⟩

end SimplicityTest
end OIT

#check OIT.SimplicityTest.simplicity_independent
#check OIT.SimplicityTest.global_root_unique
#check OIT.SimplicityTest.root_two_parts
#check OIT.SimplicityTest.weak_bridge_iff
#check OIT.SimplicityTest.weak_bridge_target
#print axioms OIT.SimplicityTest.composite_base
#print axioms OIT.SimplicityTest.empty_base
#print axioms OIT.SimplicityTest.root_two_parts
#print axioms OIT.SimplicityTest.global_root_unique
#print axioms OIT.SimplicityTest.composite_no_target
#print axioms OIT.SimplicityTest.empty_target
#print axioms OIT.SimplicityTest.simplicity_independent
#print axioms OIT.SimplicityTest.transfer_implies_weak
#print axioms OIT.SimplicityTest.weak_bridge_iff
#print axioms OIT.SimplicityTest.weak_bridge_target

/-! OIT application: passive potency, individuation and essence/esse.
These are first-order structural reconstructions, not formalizations of all
Thomistic metaphysics or modal arguments. New proofs require Lean checking.
The preceding checked source is preserved byte for byte. -/
namespace OIT
namespace ThomisticAudit
open SimplicityTest

-- Passive potency: actualization does not exhaust merely possessed potency.
def ActualizationBase (m : Model) (K : m.D → Prop) (A : m.D → m.D → Prop) : Prop :=
  (∀ x y, A x y → m.R x y) ∧ (∀ x y, A x y → K y) ∧ (∃ x y, A x y)

def ActBase (m : Model) (P : m.D → m.D → Prop) (K : m.D → Prop)
    (A : m.D → m.D → Prop) : Prop :=
  StrongBase m P ∧ Target m P ∧ ActualizationBase m K A

def PureRoot (m : Model) (K : m.D → Prop) : Prop := ∃ x, Root m x ∧ ¬ K x

def starAct (x y : Fin 3) : Prop := x = 0 ∧ y ≠ 0
def limitedPotency (x : Fin 3) : Prop := x ≠ 0
def fullPotency (_ : Fin 3) : Prop := True

theorem act_positive_base : ActBase star emptyParts limitedPotency starAct := by
  refine ⟨empty_base, empty_target, ?_, ?_, ?_⟩
  · intro x y h; exact h
  · intro x y h; exact h.2
  · exact ⟨0, 1, rfl, by decide⟩

theorem act_negative_base : ActBase star emptyParts fullPotency starAct := by
  refine ⟨empty_base, empty_target, ?_, ?_, ?_⟩
  · intro x y h; exact h
  · intro x y h; exact True.intro
  · exact ⟨0, 1, rfl, by decide⟩

theorem act_positive : PureRoot star limitedPotency :=
  ⟨0, star_root_zero, fun h => h rfl⟩

theorem act_negative : ¬ PureRoot star fullPotency := by
  rintro ⟨x, hx, hn⟩
  exact hn True.intro

theorem pure_act_independent :
    (¬ ∀ (m : Model) (P : m.D → m.D → Prop) (K : m.D → Prop) (A : m.D → m.D → Prop),
      ActBase m P K A → PureRoot m K) ∧
    (¬ ∀ (m : Model) (P : m.D → m.D → Prop) (K : m.D → Prop) (A : m.D → m.D → Prop),
      ActBase m P K A → ¬ PureRoot m K) := by
  exact ⟨fun h => act_negative (h star emptyParts fullPotency starAct act_negative_base),
    fun h => h star emptyParts limitedPotency starAct act_positive_base act_positive⟩

def PotencyBridge (m : Model) (K : m.D → Prop) : Prop :=
  ∀ x, m.sphere x → K x → Derived m x

theorem potency_bridge_iff (m : Model) (K : m.D → Prop) :
    PotencyBridge m K ↔ ∀ x, Root m x → ¬ K x := by
  classical
  constructor
  · intro h x hx hk; exact hx.2 (h x hx.1 hk)
  · intro h x hx hk
    by_contra hn
    exact h x ⟨hx, hn⟩ hk

theorem potency_bridge_target (m : Model) (K : m.D → Prop)
    (h : PotencyBridge m K) (ho : Omega m) : PureRoot m K := by
  obtain ⟨x, hx, hn⟩ := ho
  exact ⟨x, ⟨hx, hn⟩, fun hk => hn (h x hx hk)⟩

-- Esse: E is a primitive proxy for essence/esse identity, not a definition
-- of metaphysical identity. Three differentiation relations are primitive.
def AtMostOne (m : Model) (E : m.D → Prop) : Prop :=
  ∀ x y, E x → E y → x = y

def ExactlyOne (m : Model) (E : m.D → Prop) : Prop :=
  ∃ x, E x ∧ ∀ y, E y → y = x

def NoModes (m : Model) (E : m.D → Prop) (D M L : m.D → m.D → Prop) : Prop :=
  ∀ x y, E x → E y → ¬ D x y ∧ ¬ M x y ∧ ¬ L x y

def Exhaustive (m : Model) (E : m.D → Prop) (D M L : m.D → m.D → Prop) : Prop :=
  ∀ x y, E x → E y → x ≠ y → D x y ∨ M x y ∨ L x y

theorem exhaustiveness_suffices (m : Model) (E : m.D → Prop)
    (D M L : m.D → m.D → Prop) (hn : NoModes m E D M L)
    (he : Exhaustive m E D M L) : AtMostOne m E := by
  classical
  intro x y hx hy
  by_contra hne
  obtain ⟨hd, hm, hl⟩ := hn x y hx hy
  rcases he x y hx hy hne with h | h | h
  · exact hd h
  · exact hm h
  · exact hl h

theorem exhaustiveness_iff (m : Model) (E : m.D → Prop)
    (D M L : m.D → m.D → Prop) (hn : NoModes m E D M L) :
    Exhaustive m E D M L ↔ AtMostOne m E := by
  constructor
  · exact exhaustiveness_suffices m E D M L hn
  · intro h x y hx hy hne
    exact (hne (h x y hx hy)).elim

-- Two roots jointly ground a common dependent. No unique root assumed.
abbrev twin : Model where
  D := Fin 3
  R := fun u v => u ≠ 2 ∧ v = 2
  sphere := fun _ => True
  marker := fun v => v = 2

def twinEsse (x : Fin 3) : Prop := x ≠ 2
def starEsse (x : Fin 3) : Prop := x = 0

theorem twin_basis : Basis twin := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x h; exact h.1 h.2
  · intro x y z hxy hyz; exact (hyz.1 hxy.2).elim
  · intro x y h; exact ⟨True.intro, True.intro⟩
  · exact ⟨0, True.intro⟩
  · exact ⟨2, rfl⟩
  · intro x h; exact ⟨0, by decide, h⟩

theorem twin_root (x : Fin 3) : Root twin x ↔ twinEsse x := by
  constructor
  · intro h he; exact h.2 ⟨0, by decide, he⟩
  · intro h; exact ⟨True.intro, fun ⟨y, hy⟩ => h hy.2⟩

theorem twin_coverage : BridgeOmega twin := by
  intro x hx
  by_cases h : x = 2
  · exact ⟨0, True.intro, ((twin_root 0).mpr (by decide : (0 : Fin 3) ≠ 2)).2,
      Or.inr ⟨by decide, h⟩⟩
  · exact ⟨x, True.intro, ((twin_root x).mpr h).2, Or.inl rfl⟩

-- Stronger than mere absence of differentiation: E is exactly the root
-- predicate, every E has no proper parts or passive potency, and there is E.
def EsseBase (m : Model) (E K : m.D → Prop) (P D M L : m.D → m.D → Prop) : Prop :=
  Basis m ∧ BridgeOmega m ∧ StrictParts m P ∧ (∃ x, E x) ∧
    (∀ x, E x ↔ Root m x) ∧ (∀ x, E x → Simple m P x ∧ ¬ K x) ∧ NoModes m E D M L

def noPotency (_ : Fin 3) : Prop := False

theorem twin_esse_base : EsseBase twin twinEsse noPotency emptyParts emptyParts emptyParts emptyParts := by
  refine ⟨twin_basis, twin_coverage, ?_, ⟨0, (by decide : (0 : Fin 3) ≠ 2)⟩, ?_, ?_, ?_⟩
  · exact ⟨fun x h => h, fun x y z h _ => h.elim⟩
  · intro x; exact (twin_root x).symm
  · intro x hx; exact ⟨fun ⟨y, hy⟩ => hy, fun h => h⟩
  · intro x y hx hy; exact ⟨fun h => h, fun h => h, fun h => h⟩

theorem star_esse_base : EsseBase star starEsse noPotency emptyParts emptyParts emptyParts emptyParts := by
  refine ⟨star_basis, global_implies_coverage star star_global, empty_strict, ⟨0, rfl⟩, ?_, ?_, ?_⟩
  · intro x; exact (star_root_unique x).symm
  · intro x hx; exact ⟨fun ⟨y, hy⟩ => hy, fun h => h⟩
  · intro x y hx hy; exact ⟨fun h => h, fun h => h, fun h => h⟩

theorem twin_not_unique : ¬ ExactlyOne twin twinEsse := by
  rintro ⟨x, hx, hall⟩
  have h0 := hall 0 (by decide : (0 : Fin 3) ≠ 2)
  have h1 := hall 1 (by decide : (1 : Fin 3) ≠ 2)
  exact (by decide : (0 : Fin 3) ≠ 1) (h0.trans h1.symm)

theorem star_unique : ExactlyOne star starEsse := ⟨0, rfl, fun y h => h⟩

theorem esse_uniqueness_independent :
    (¬ ∀ (m : Model) (E K : m.D → Prop) (P D M L : m.D → m.D → Prop),
      EsseBase m E K P D M L → ExactlyOne m E) ∧
    (¬ ∀ (m : Model) (E K : m.D → Prop) (P D M L : m.D → m.D → Prop),
      EsseBase m E K P D M L → ¬ ExactlyOne m E) := by
  exact ⟨fun h => twin_not_unique (h twin twinEsse noPotency emptyParts emptyParts emptyParts emptyParts twin_esse_base),
    fun h => h star starEsse noPotency emptyParts emptyParts emptyParts emptyParts star_esse_base star_unique⟩

-- Distinction-to-dependence is valid conditionally; without a root it
-- does not entail pure esse. Conceptual separability is not treated as a
-- modal operator or an epistemic logic: it is only a primitive proxy.
def DistinctionBridge (m : Model) (E : m.D → Prop) : Prop :=
  ∀ x, m.sphere x → ¬ E x → Derived m x

theorem distinction_bridge_root (m : Model) (E : m.D → Prop)
    (h : DistinctionBridge m E) : ∀ x, Root m x → E x := by
  classical
  intro x hx
  by_contra hn
  exact hx.2 (h x hx.1 hn)

theorem distinction_bridge_exists (m : Model) (E : m.D → Prop)
    (h : DistinctionBridge m E) (ho : Omega m) : ∃ x, Root m x ∧ E x := by
  obtain ⟨x, hx, hn⟩ := ho
  exact ⟨x, ⟨hx, hn⟩, distinction_bridge_root m E h x ⟨hx, hn⟩⟩

theorem distinction_without_root :
    ∃ (m : Model) (E : m.D → Prop), Basis m ∧ DistinctionBridge m E ∧
      (∃ x, m.sphere x ∧ ¬ E x) ∧ ¬ (∃ x, E x) := by
  refine ⟨regress, fun _ => False, regress_basis, ?_, ⟨Nat.zero, True.intro, fun h => h⟩, ?_⟩
  · intro x hx hn; exact ⟨Nat.succ x, Nat.lt_succ_self x⟩
  · rintro ⟨x, hx⟩; exact hx

-- A nonempty conceptual-separability predicate C, on its own, is
-- compatible with either interpretation of metaphysical identity E.
theorem conceptual_proxy_independent :
    (¬ ∀ (m : Model) (C E : m.D → Prop), Basis m → (∃ x, C x) →
      (∀ x, C x → ¬ E x)) ∧
    (¬ ∀ (m : Model) (C E : m.D → Prop), Basis m → (∃ x, C x) →
      ¬ (∀ x, C x → ¬ E x)) := by
  constructor
  · intro h
    exact h star (fun x => x = 1) (fun _ => True) star_basis ⟨1, rfl⟩ 1 rfl True.intro
  · intro h
    exact h star (fun x => x = 1) (fun _ => False) star_basis ⟨1, rfl⟩ (fun x hc he => he)

end ThomisticAudit
end OIT

#check OIT.ThomisticAudit.pure_act_independent
#check OIT.ThomisticAudit.potency_bridge_iff
#check OIT.ThomisticAudit.esse_uniqueness_independent
#check OIT.ThomisticAudit.exhaustiveness_iff
#check OIT.ThomisticAudit.distinction_bridge_exists
#check OIT.ThomisticAudit.distinction_without_root
#check OIT.ThomisticAudit.conceptual_proxy_independent
#print axioms OIT.ThomisticAudit.act_positive_base
#print axioms OIT.ThomisticAudit.act_negative_base
#print axioms OIT.ThomisticAudit.pure_act_independent
#print axioms OIT.ThomisticAudit.potency_bridge_iff
#print axioms OIT.ThomisticAudit.potency_bridge_target
#print axioms OIT.ThomisticAudit.twin_basis
#print axioms OIT.ThomisticAudit.twin_coverage
#print axioms OIT.ThomisticAudit.twin_esse_base
#print axioms OIT.ThomisticAudit.star_esse_base
#print axioms OIT.ThomisticAudit.twin_not_unique
#print axioms OIT.ThomisticAudit.esse_uniqueness_independent
#print axioms OIT.ThomisticAudit.exhaustiveness_suffices
#print axioms OIT.ThomisticAudit.exhaustiveness_iff
#print axioms OIT.ThomisticAudit.distinction_bridge_root
#print axioms OIT.ThomisticAudit.distinction_bridge_exists
#print axioms OIT.ThomisticAudit.distinction_without_root
#print axioms OIT.ThomisticAudit.conceptual_proxy_independent

/-! OIT application: Schmid/Gel individuation dispute.
First-order reconstructions with reified feature codes and distinction facts.
Feature codes need not represent every property in the metatheory. Neither
modal necessity nor the metaphysical nature of esse is defined by this test.
The previous user-checked source is retained byte for byte. -/
namespace OIT
namespace IndividuationAudit
open SimplicityTest ThomisticAudit

-- H f x: object x exemplifies the qualitative feature with code f.
def SameFeatures (m : Model) (H : m.D → m.D → Prop) (x y : m.D) : Prop :=
  ∀ f, H f x ↔ H f y

def RestrictedIoI (m : Model) (E : m.D → Prop) (H : m.D → m.D → Prop) : Prop :=
  ∀ x y, E x → E y → SameFeatures m H x y → x = y

def EqualFeatures (m : Model) (E : m.D → Prop) (H : m.D → m.D → Prop) : Prop :=
  ∀ x y, E x → E y → SameFeatures m H x y

theorem restricted_ioi_iff (m : Model) (E : m.D → Prop) (H : m.D → m.D → Prop)
    (h : EqualFeatures m E H) : RestrictedIoI m E H ↔ AtMostOne m E := by
  constructor
  · intro hi x y hx hy; exact hi x y hx hy (h x y hx hy)
  · intro hu x y hx hy _; exact hu x y hx hy

-- Nontrivial qualitative features: both roots exemplify feature 2;
-- the common dependent does not. The two roots also have identical
-- incoming/outgoing dependence profiles (with respect to every node).
def twinFeatures (f x : Fin 3) : Prop := f = 2 ∧ twinEsse x

theorem twin_equal_features : EqualFeatures twin twinEsse twinFeatures := by
  intro x y hx hy f
  exact ⟨fun h => ⟨h.1, hy⟩, fun h => ⟨h.1, hx⟩⟩

theorem twin_same_dependence :
    (∀ z : Fin 3, twin.R 0 z ↔ twin.R 1 z) ∧
    (∀ z : Fin 3, twin.R z 0 ↔ twin.R z 1) := by
  constructor
  · intro z
    change ((0 : Fin 3) ≠ 2 ∧ z = 2) ↔ ((1 : Fin 3) ≠ 2 ∧ z = 2)
    exact ⟨fun h => ⟨by decide, h.2⟩, fun h => ⟨by decide, h.2⟩⟩
  · intro z
    change (z ≠ 2 ∧ (0 : Fin 3) = 2) ↔ (z ≠ 2 ∧ (1 : Fin 3) = 2)
    exact ⟨fun h => ((by decide : (0 : Fin 3) ≠ 2) h.2).elim,
      fun h => ((by decide : (1 : Fin 3) ≠ 2) h.2).elim⟩

theorem twin_primitive_candidate :
    EsseBase twin twinEsse noPotency emptyParts emptyParts emptyParts emptyParts ∧
    EqualFeatures twin twinEsse twinFeatures ∧
    ¬ RestrictedIoI twin twinEsse twinFeatures := by
  refine ⟨twin_esse_base, twin_equal_features, ?_⟩
  intro h
  have he := h 0 1 (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
    (twin_equal_features 0 1 (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2))
  exact (by decide : (0 : Fin 3) ≠ 1) he

-- Regress: m.D now represents distinction facts, not substances.
-- N selects facts subject to the demand for another explanation.
-- Closure is substantive: each demanded fact has an explanatory
-- predecessor which is itself subject to that same demand.
def ClosedDemand (m : Model) (N : m.D → Prop) : Prop :=
  ∀ d, N d → ∃ e, N e ∧ m.R e d

theorem closed_demand_no_terminal (m : Model) (N : m.D → Prop)
    (h : ClosedDemand m N) : ¬ ∃ d, N d ∧ ¬ Derived m d := by
  rintro ⟨d, hd, hn⟩
  obtain ⟨e, _, he⟩ := h d hd
  exact hn ⟨e, he⟩

theorem closed_demand_regress (m : Model) (N : m.D → Prop)
    (h : ClosedDemand m N) (hne : ∃ d, N d) : Extension.HasRegress m := by
  classical
  obtain ⟨d, hd⟩ := hne
  let step : {x : m.D // N x} → {x : m.D // N x} := fun x =>
    ⟨Classical.choose (h x.1 x.2), (Classical.choose_spec (h x.1 x.2)).1⟩
  let seq : Nat → {x : m.D // N x} := fun n =>
    Nat.rec ⟨d, hd⟩ (fun _ x => step x) n
  refine ⟨fun n => (seq n).1, ?_⟩
  intro n
  change m.R (step (seq n)).1 (seq n).1
  exact (Classical.choose_spec (h (seq n).1 (seq n).2)).2

theorem closed_demand_incompatible_wf (m : Model) (N : m.D → Prop)
    (h : ClosedDemand m N) (hw : WellFounded m.R) (hne : ∃ d, N d) : False := by
  obtain ⟨d, hd⟩ := hne
  have hn : ∀ x : m.D, ¬ N x := by
    intro x
    refine hw.induction (C := fun z => ¬ N z) x ?_
    intro z ih hz
    obtain ⟨e, he, hr⟩ := h z hz
    exact ih e hr he
  exact hn d hd

-- The regress is consistent with Basis. Hence a regress is not
-- automatically vicious or inconsistent.
theorem closed_demand_consistent :
    Basis regress ∧ ClosedDemand regress (fun _ => True) ∧ Extension.HasRegress regress := by
  refine ⟨regress_basis, ?_, ?_⟩
  · intro d hd; exact ⟨Nat.succ d, True.intro, Nat.lt_succ_self d⟩
  · exact ⟨fun n => n, fun n => Nat.lt_succ_self n⟩

-- Gel-style restriction: require an explanation at the substance-
-- distinction level, but not automatically at the feature level.
-- In this model true is the substance distinction, false the feature
-- distinction. Both are facts; only true is subject to the demand.
def LevelDemand (m : Model) (N : m.D → Prop) : Prop :=
  ∀ d, N d → Derived m d

theorem restricted_demand_consistent :
    Basis pair ∧ LevelDemand pair (fun x => x = true) ∧
    (∃ d : pair.D, ¬ (d = true) ∧ ¬ Derived pair d) ∧
    ¬ ClosedDemand pair (fun x => x = true) := by
  refine ⟨pair_basis, ?_, ?_, ?_⟩
  · intro d hd; exact ⟨false, rfl, hd⟩
  · refine ⟨false, (by decide : false ≠ true), ?_⟩
    rintro ⟨e, he⟩
    exact (by decide : false ≠ true) he.2
  · intro h
    obtain ⟨e, he, hr⟩ := h true rfl
    exact (by decide : false ≠ true) (hr.1.symm.trans he)

end IndividuationAudit
end OIT

#check OIT.IndividuationAudit.restricted_ioi_iff
#check OIT.IndividuationAudit.twin_primitive_candidate
#check OIT.IndividuationAudit.closed_demand_regress
#check OIT.IndividuationAudit.closed_demand_incompatible_wf
#check OIT.IndividuationAudit.restricted_demand_consistent
#print axioms OIT.IndividuationAudit.restricted_ioi_iff
#print axioms OIT.IndividuationAudit.twin_equal_features
#print axioms OIT.IndividuationAudit.twin_same_dependence
#print axioms OIT.IndividuationAudit.twin_primitive_candidate
#print axioms OIT.IndividuationAudit.closed_demand_no_terminal
#print axioms OIT.IndividuationAudit.closed_demand_regress
#print axioms OIT.IndividuationAudit.closed_demand_incompatible_wf
#print axioms OIT.IndividuationAudit.closed_demand_consistent
#print axioms OIT.IndividuationAudit.restricted_demand_consistent

/-! OIT application: testing the substance/property restriction of IoI.
Separate types for substance objects and qualitative feature codes. The
base grants distinct extensions to distinct feature codes and requires
all features to be instantiated and every object to have a feature.
Neither the full metaphysical nature of properties nor a grounding
relation on facts of identity is defined by this incidence model.
This tests a structural justification for restricted IoI, not all of Gel's
arguments or his modal variant. The checked previous file is unchanged. -/
namespace OIT
namespace LevelRestrictionAudit
open SimplicityTest ThomisticAudit

-- H f x says substance x has qualitative property f.
def TypedBase {X F : Type} (H : F → X → Prop) : Prop :=
  (∀ x, ∃ f, H f x) ∧ (∀ f, ∃ x, H f x) ∧
    (∀ f g, f ≠ g → ∃ x, H f x ∧ ¬ H g x)

def SameTypedFeatures {X F : Type} (H : F → X → Prop) (x y : X) : Prop :=
  ∀ f, H f x ↔ H f y

def TypedIoI {X F : Type} (H : F → X → Prop) : Prop :=
  ∀ x y, SameTypedFeatures H x y → x = y

-- Both models have 3 objects and 2 features. In both, each feature
-- is instantiated, every object has a feature, and distinct features
-- have distinct extensions (even incomparable extensions).
def shared (f : Bool) (x : Fin 3) : Prop :=
  (f = true ∧ x ≠ 2) ∨ (f = false ∧ x = 2)

def separated (f : Bool) (x : Fin 3) : Prop :=
  (f = true ∧ x ≠ 1) ∨ (f = false ∧ x ≠ 0)

theorem shared_base : TypedBase shared := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = 2
    · exact ⟨false, Or.inr ⟨rfl, hx⟩⟩
    · exact ⟨true, Or.inl ⟨rfl, hx⟩⟩
  · intro f
    cases f
    · exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, by decide⟩⟩
  · intro f g h
    cases f <;> cases g
    · exact (h rfl).elim
    · refine ⟨2, Or.inr ⟨rfl, rfl⟩, ?_⟩
      intro hbad
      rcases hbad with hbad | hbad
      · exact hbad.2 rfl
      · exact (by decide : true ≠ false) hbad.1
    · refine ⟨0, Or.inl ⟨rfl, by decide⟩, ?_⟩
      intro hbad
      rcases hbad with hbad | hbad
      · exact (by decide : false ≠ true) hbad.1
      · exact (by decide : (0 : Fin 3) ≠ 2) hbad.2
    · exact (h rfl).elim

theorem separated_base : TypedBase separated := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = 1
    · exact ⟨false, Or.inr ⟨rfl, fun h => (by decide : (1 : Fin 3) ≠ 0) (hx.symm.trans h)⟩⟩
    · exact ⟨true, Or.inl ⟨rfl, hx⟩⟩
  · intro f
    cases f
    · exact ⟨1, Or.inr ⟨rfl, by decide⟩⟩
    · exact ⟨0, Or.inl ⟨rfl, by decide⟩⟩
  · intro f g h
    cases f <;> cases g
    · exact (h rfl).elim
    · refine ⟨1, Or.inr ⟨rfl, by decide⟩, ?_⟩
      intro hbad
      rcases hbad with hbad | hbad
      · exact hbad.2 rfl
      · exact (by decide : true ≠ false) hbad.1
    · refine ⟨0, Or.inl ⟨rfl, by decide⟩, ?_⟩
      intro hbad
      rcases hbad with hbad | hbad
      · exact (by decide : false ≠ true) hbad.1
      · exact hbad.2 rfl
    · exact (h rfl).elim

theorem shared_twins : SameTypedFeatures shared 0 1 := by
  intro f
  cases f <;> simp [shared]

theorem shared_not_ioi : ¬ TypedIoI shared := by
  intro h
  exact (by decide : (0 : Fin 3) ≠ 1) (h 0 1 shared_twins)

theorem separated_ioi : TypedIoI separated := by
  intro x y h
  have ht := h true
  have hf := h false
  fin_cases x <;> fin_cases y <;> simp_all [separated]

-- Even strong property separation does not force object separation.
theorem typed_independence :
    (¬ ∀ H : Bool → Fin 3 → Prop, TypedBase H → TypedIoI H) ∧
    (¬ ∀ H : Bool → Fin 3 → Prop, TypedBase H → ¬ TypedIoI H) := by
  exact ⟨fun h => shared_not_ioi (h shared shared_base),
    fun h => h separated separated_base separated_ioi⟩

-- Connect the typed countermodel to the checked OIT two-root model.
-- Both roots have identical features, while property codes remain
-- distinct and extensionally separated. Not a modal countermodel.
theorem pure_esse_typed_counterexample :
    EsseBase twin twinEsse noPotency emptyParts emptyParts emptyParts emptyParts ∧
    TypedBase shared ∧ SameTypedFeatures shared 0 1 ∧
    twinEsse 0 ∧ twinEsse 1 ∧ (0 : Fin 3) ≠ 1 ∧ ¬ TypedIoI shared := by
  exact ⟨twin_esse_base, shared_base, shared_twins,
    (by decide : (0 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 2), by decide, shared_not_ioi⟩

end LevelRestrictionAudit
end OIT

#check OIT.LevelRestrictionAudit.typed_independence
#check OIT.LevelRestrictionAudit.pure_esse_typed_counterexample
#print axioms OIT.LevelRestrictionAudit.shared_base
#print axioms OIT.LevelRestrictionAudit.separated_base
#print axioms OIT.LevelRestrictionAudit.shared_twins
#print axioms OIT.LevelRestrictionAudit.shared_not_ioi
#print axioms OIT.LevelRestrictionAudit.separated_ioi
#print axioms OIT.LevelRestrictionAudit.typed_independence
#print axioms OIT.LevelRestrictionAudit.pure_esse_typed_counterexample

/-! OIT Property Completeness Audit.
   Incidence H f x is a two-sorted first-order relation; the closure,
   extensionality, separation and singleton conditions quantify only over
   object and feature codes. InvariantComplete is a metatheoretic semantic
   richness condition (quantifies over predicates in Lean), not a claim
   that unrestricted comprehension is a single first-order sentence.
   We do not retain TypedBase's pairwise incomparability and nonempty
   extension requirements when adding top and bottom: those requirements
   are incompatible with a nontrivial Boolean algebra of extensions.
   The pure-esse predicate remains the proxy of ThomisticAudit.
-/
namespace OIT
namespace PropertyCompletenessAudit
open SimplicityTest ThomisticAudit LevelRestrictionAudit

-- Extensional identity of properties is distinct from identity of objects.
def Extensional {X F : Type} (H : F → X → Prop) : Prop :=
  ∀ f g, (∀ x, H f x ↔ H g x) → f = g

def HasTop {X F : Type} (H : F → X → Prop) : Prop :=
  ∃ f, ∀ x, H f x

def BooleanClosed {X F : Type} (H : F → X → Prop) : Prop :=
  HasTop H ∧ (∃ f, ∀ x, ¬ H f x) ∧
    (∀ f, ∃ g, ∀ x, H g x ↔ ¬ H f x) ∧
    (∀ f g, ∃ k, ∀ x, H k x ↔ (H f x ∧ H g x)) ∧
    (∀ f g, ∃ k, ∀ x, H k x ↔ (H f x ∨ H g x))

-- The old base requires every distinct ordered pair of feature codes to
-- have a witness in the first extension but outside the second.
-- Hence adding a top forces the feature domain to be a singleton.
theorem typed_base_top_collapses {X F : Type} (H : F → X → Prop)
    (hb : TypedBase H) (ht : HasTop H) : ∃ t : F, ∀ f : F, f = t := by
  classical
  obtain ⟨t, ht⟩ := ht
  refine ⟨t, ?_⟩
  intro f
  by_contra hne
  obtain ⟨x, _, hx⟩ := hb.2.2 f t hne
  exact hx (ht x)

-- First-order richness principles, with distinct strengths in general.
def PairSeparation {X F : Type} (H : F → X → Prop) : Prop :=
  ∀ x y, x ≠ y → ∃ f, H f x ∧ ¬ H f y

def SingletonRich {X F : Type} (H : F → X → Prop) : Prop :=
  ∀ x, ∃ f, ∀ y, H f y ↔ y = x

theorem singleton_implies_separation {X F : Type} (H : F → X → Prop)
    (hs : SingletonRich H) : PairSeparation H := by
  intro x y hne
  obtain ⟨f, hf⟩ := hs x
  exact ⟨f, (hf x).2 rfl, fun hy => hne ((hf y).1 hy).symm⟩

-- Under complement closure the directional separator is exactly IoI.
theorem separation_iff_ioi {X F : Type} (H : F → X → Prop)
    (hc : BooleanClosed H) : PairSeparation H ↔ TypedIoI H := by
  classical
  constructor
  · intro hs x y h
    by_contra hne
    obtain ⟨f, hx, hy⟩ := hs x y hne
    exact hy ((h f).1 hx)
  · intro hi x y hne
    by_contra hn
    apply hne
    apply hi x y
    intro f
    constructor
    · intro hx
      by_contra hy
      exact hn ⟨f, hx, hy⟩
    · intro hy
      by_contra hx
      obtain ⟨g, hg⟩ := hc.2.2.1 f
      exact hn ⟨g, (hg x).2 hx, fun hgy => (hg y).1 hgy hy⟩

-- All predicates on a qualitative quotient are available as feature codes.
def Pullback {X Y : Type} (q : X → Y) (f : Y → Prop) (x : X) : Prop :=
  f (q x)

def InvariantComplete {X F : Type} (H : F → X → Prop)
    (K : X → X → Prop) : Prop :=
  ∀ Q : X → Prop, (∀ x y, K x y → (Q x ↔ Q y)) →
    ∃ f, ∀ x, H f x ↔ Q x

theorem pullback_boolean {X Y : Type} (q : X → Y) : BooleanClosed (Pullback q) := by
  refine ⟨⟨fun _ => True, fun _ => True.intro⟩, ⟨fun _ => False, fun _ h => h⟩, ?_, ?_, ?_⟩
  · intro f
    exact ⟨fun b => ¬ f b, fun _ => Iff.rfl⟩
  · intro f g
    exact ⟨fun b => f b ∧ g b, fun _ => Iff.rfl⟩
  · intro f g
    exact ⟨fun b => f b ∨ g b, fun _ => Iff.rfl⟩

theorem pullback_extensional {X Y : Type} (q : X → Y) (r : Y → X)
    (hr : ∀ b, q (r b) = b) : Extensional (Pullback q) := by
  intro f g h
  funext b
  apply propext
  simpa only [Pullback, hr b] using h (r b)

theorem pullback_invariant {X Y : Type} (q : X → Y) (f : Y → Prop)
    (x y : X) (h : q x = q y) : Pullback q f x ↔ Pullback q f y := by
  simp only [Pullback, h]

theorem pullback_complete {X Y : Type} (q : X → Y) (r : Y → X)
    (hr : ∀ b, q (r b) = b) :
    InvariantComplete (Pullback q) (fun x y => q x = q y) := by
  intro Q hQ
  refine ⟨fun b => Q (r b), ?_⟩
  intro x
  exact hQ (r (q x)) x (hr (q x))

-- All extensions on the quotient distinguish exactly the quotient classes.
theorem pullback_same_iff {X Y : Type} (q : X → Y) (x y : X) :
    SameTypedFeatures (Pullback q) x y ↔ q x = q y := by
  constructor
  · intro h
    exact ((h (fun b => b = q x)).1 rfl).symm
  · intro h f
    exact pullback_invariant q f x y h

theorem pullback_ioi_iff_injective {X Y : Type} (q : X → Y) :
    TypedIoI (Pullback q) ↔ Function.Injective q := by
  constructor
  · intro h x y hxy
    exact h x y ((pullback_same_iff q x y).2 hxy)
  · intro h x y hxy
    exact h ((pullback_same_iff q x y).1 hxy)

-- Quotient of the already checked twin model: 0 and 1 share a class;
-- the dependent 2 belongs to the other class.
def classOf (x : Fin 3) : Bool := decide (x = 2)
def representative (b : Bool) : Fin 3 := if b then 2 else 0

theorem representative_section (b : Bool) : classOf (representative b) = b := by
  cases b <;> rfl

abbrev qualitativeH := Pullback classOf
abbrev unrestrictedH := Pullback (fun x : Fin 3 => x)

theorem qualitative_complete :
    BooleanClosed qualitativeH ∧ Extensional qualitativeH ∧
      InvariantComplete qualitativeH (fun x y => classOf x = classOf y) := by
  exact ⟨pullback_boolean classOf,
    pullback_extensional classOf representative representative_section,
    pullback_complete classOf representative representative_section⟩

theorem qualitative_twins : SameTypedFeatures qualitativeH 0 1 := by
  exact (pullback_same_iff classOf 0 1).2 rfl

theorem qualitative_not_ioi : ¬ TypedIoI qualitativeH := by
  intro h
  exact (by decide : (0 : Fin 3) ≠ 1) (h 0 1 qualitative_twins)

theorem qualitative_not_singleton : ¬ SingletonRich qualitativeH := by
  intro h
  obtain ⟨f, hf⟩ := h 0
  have h0 := (hf 0).2 rfl
  have h1 := (qualitative_twins f).1 h0
  exact (by decide : (1 : Fin 3) ≠ 0) ((hf 1).1 h1)

theorem unrestricted_rich : BooleanClosed unrestrictedH ∧
    Extensional unrestrictedH ∧ SingletonRich unrestrictedH ∧ TypedIoI unrestrictedH := by
  refine ⟨pullback_boolean (fun x : Fin 3 => x),
    pullback_extensional (fun x : Fin 3 => x) (fun x => x) (fun _ => rfl), ?_, ?_⟩
  · intro x
    exact ⟨fun y => y = x, fun _ => Iff.rfl⟩
  · apply (pullback_ioi_iff_injective (fun x : Fin 3 => x)).2
    intro x y hxy
    exact hxy

-- Independence across explicitly exhibited feature domains, with the same
-- three objects. This is not a fixed-cardinality result for feature codes.
theorem boolean_extensional_independence :
    (∃ (F : Type) (H : F → Fin 3 → Prop), BooleanClosed H ∧ Extensional H ∧ ¬ TypedIoI H) ∧
    (∃ (F : Type) (H : F → Fin 3 → Prop), BooleanClosed H ∧ Extensional H ∧ TypedIoI H) := by
  exact ⟨⟨Bool → Prop, qualitativeH, qualitative_complete.1, qualitative_complete.2.1, qualitative_not_ioi⟩,
    ⟨Fin 3 → Prop, unrestrictedH, unrestricted_rich.1, unrestricted_rich.2.1, unrestricted_rich.2.2.2⟩⟩

-- Relative completeness does not establish absolute singleton richness
-- and does not rule out two pure-esse proxies in the same qualitative class.
theorem pure_esse_complete_counterexample :
    EsseBase twin twinEsse noPotency emptyParts emptyParts emptyParts emptyParts ∧
    BooleanClosed qualitativeH ∧ Extensional qualitativeH ∧
    InvariantComplete qualitativeH (fun x y => classOf x = classOf y) ∧
    SameTypedFeatures qualitativeH 0 1 ∧ twinEsse 0 ∧ twinEsse 1 ∧
    (0 : Fin 3) ≠ 1 ∧ ¬ TypedIoI qualitativeH := by
  exact ⟨twin_esse_base, qualitative_complete.1, qualitative_complete.2.1,
    qualitative_complete.2.2, qualitative_twins, (by decide : (0 : Fin 3) ≠ 2),
    (by decide : (1 : Fin 3) ≠ 2), by decide, qualitative_not_ioi⟩

-- If E-objects have the same incidence profile, the claim that features
-- separate E-objects is precisely their at-most-one assertion.
def RestrictedSeparation (m : Model) (E : m.D → Prop) {F : Type}
    (H : F → m.D → Prop) : Prop :=
  ∀ x y, E x → E y → x ≠ y → ∃ f, H f x ∧ ¬ H f y

theorem restricted_separation_iff_unique (m : Model) (E : m.D → Prop)
    {F : Type} (H : F → m.D → Prop)
    (he : ∀ x y, E x → E y → SameTypedFeatures H x y) :
    RestrictedSeparation m E H ↔ AtMostOne m E := by
  classical
  constructor
  · intro hs x y hx hy
    by_contra hne
    obtain ⟨f, hfx, hfy⟩ := hs x y hx hy hne
    exact hfy ((he x y hx hy f).1 hfx)
  · intro hu x y hx hy hne
    exact (hne (hu x y hx hy)).elim

end PropertyCompletenessAudit
end OIT

#check OIT.PropertyCompletenessAudit.typed_base_top_collapses
#check OIT.PropertyCompletenessAudit.separation_iff_ioi
#check OIT.PropertyCompletenessAudit.pullback_ioi_iff_injective
#check OIT.PropertyCompletenessAudit.qualitative_complete
#check OIT.PropertyCompletenessAudit.boolean_extensional_independence
#check OIT.PropertyCompletenessAudit.pure_esse_complete_counterexample
#check OIT.PropertyCompletenessAudit.restricted_separation_iff_unique
#print axioms OIT.PropertyCompletenessAudit.typed_base_top_collapses
#print axioms OIT.PropertyCompletenessAudit.singleton_implies_separation
#print axioms OIT.PropertyCompletenessAudit.separation_iff_ioi
#print axioms OIT.PropertyCompletenessAudit.pullback_boolean
#print axioms OIT.PropertyCompletenessAudit.pullback_extensional
#print axioms OIT.PropertyCompletenessAudit.pullback_invariant
#print axioms OIT.PropertyCompletenessAudit.pullback_complete
#print axioms OIT.PropertyCompletenessAudit.pullback_same_iff
#print axioms OIT.PropertyCompletenessAudit.pullback_ioi_iff_injective
#print axioms OIT.PropertyCompletenessAudit.representative_section
#print axioms OIT.PropertyCompletenessAudit.qualitative_complete
#print axioms OIT.PropertyCompletenessAudit.qualitative_twins
#print axioms OIT.PropertyCompletenessAudit.qualitative_not_ioi
#print axioms OIT.PropertyCompletenessAudit.qualitative_not_singleton
#print axioms OIT.PropertyCompletenessAudit.unrestricted_rich
#print axioms OIT.PropertyCompletenessAudit.boolean_extensional_independence
#print axioms OIT.PropertyCompletenessAudit.pure_esse_complete_counterexample
#print axioms OIT.PropertyCompletenessAudit.restricted_separation_iff_unique

/-! OIT Structural Indiscernibility Audit.
    The object language is first-order with equality, unary and binary
    relation symbols, no constants, and de Bruijn variables. We encode
    two sorts by disjoint union and unary sort predicates. Quantifiers
    over either sort can be expressed by relativization. Feature codes
    are elements of the model, not second-order object-language variables.
    Syntactic induction is in Lean's metatheory. The pure-esse proxy
    is unchanged. No claim of indiscernibility with arbitrary parameters
    or of weak relational indiscernibility is made. -/
namespace OIT
namespace StructuralIndiscernibilityAudit
open DyadicV4 (push push_map)
open ThomisticAudit SimplicityTest PropertyCompletenessAudit

inductive SFormula (U B : Type) where
  | unary : U → Nat → SFormula U B
  | binary : B → Nat → Nat → SFormula U B
  | equal : Nat → Nat → SFormula U B
  | bot : SFormula U B
  | imp : SFormula U B → SFormula U B → SFormula U B
  | all : SFormula U B → SFormula U B

def SEval {X U B : Type} (I : U → X → Prop) (J : B → X → X → Prop)
    (ρ : Nat → X) : SFormula U B → Prop
  | .unary u i => I u (ρ i)
  | .binary b i j => J b (ρ i) (ρ j)
  | .equal i j => ρ i = ρ j
  | .bot => False
  | .imp f g => SEval I J ρ f → SEval I J ρ g
  | .all f => ∀ x, SEval I J (push x ρ) f

-- Standard automorphism invariance for this entire first-order language.
theorem automorphism_invariance {X U B : Type}
    (I : U → X → Prop) (J : B → X → X → Prop) (s : X → X)
    (hi : Function.Injective s) (hs : Function.Surjective s)
    (hu : ∀ u x, I u x ↔ I u (s x))
    (hb : ∀ b x y, J b x y ↔ J b (s x) (s y)) :
    ∀ (f : SFormula U B) (ρ : Nat → X),
      SEval I J ρ f ↔ SEval I J (fun n => s (ρ n)) f := by
  intro f
  induction f with
  | unary u i =>
    intro ρ
    exact hu u (ρ i)
  | binary b i j =>
    intro ρ
    exact hb b (ρ i) (ρ j)
  | equal i j =>
    intro ρ
    exact ⟨fun h => congrArg s h, fun h => hi h⟩
  | bot => intro ρ; rfl
  | imp f g ihf ihg =>
    intro ρ
    change (SEval I J ρ f → SEval I J ρ g) ↔
      (SEval I J (fun n => s (ρ n)) f → SEval I J (fun n => s (ρ n)) g)
    exact ⟨fun h hf => (ihg ρ).mp (h ((ihf ρ).mpr hf)),
      fun h hf => (ihg ρ).mpr (h ((ihf ρ).mp hf))⟩
  | all f ih =>
    intro ρ
    change (∀ x, SEval I J (push x ρ) f) ↔
      (∀ y, SEval I J (push y (fun n => s (ρ n))) f)
    constructor
    · intro h y
      obtain ⟨x, rfl⟩ := hs y
      rw [← push_map s x ρ]
      exact (ih (push x ρ)).mp (h x)
    · intro h x
      apply (ih (push x ρ)).mpr
      rw [push_map s x ρ]
      exact h (s x)

-- Scoped k means no free de Bruijn index >= k.
def Scoped {U B : Type} (k : Nat) : SFormula U B → Prop
  | .unary _ i => i < k
  | .binary _ i j => i < k ∧ j < k
  | .equal i j => i < k ∧ j < k
  | .bot => True
  | .imp f g => Scoped k f ∧ Scoped k g
  | .all f => Scoped (k + 1) f

-- Coincidence lemma: unused assignment entries cannot affect truth.
theorem scoped_eval_agree {X U B : Type} (I : U → X → Prop)
    (J : B → X → X → Prop) :
    ∀ (f : SFormula U B) (k : Nat) (ρ σ : Nat → X),
      Scoped k f → (∀ n, n < k → ρ n = σ n) →
        (SEval I J ρ f ↔ SEval I J σ f) := by
  intro f
  induction f with
  | unary u i =>
    intro k ρ σ hf ha
    change i < k at hf
    change I u (ρ i) ↔ I u (σ i)
    rw [ha i hf]
  | binary b i j =>
    intro k ρ σ hf ha
    change i < k ∧ j < k at hf
    change J b (ρ i) (ρ j) ↔ J b (σ i) (σ j)
    rw [ha i hf.1, ha j hf.2]
  | equal i j =>
    intro k ρ σ hf ha
    change i < k ∧ j < k at hf
    change (ρ i = ρ j) ↔ (σ i = σ j)
    rw [ha i hf.1, ha j hf.2]
  | bot => intro k ρ σ hf ha; rfl
  | imp f g ihf ihg =>
    intro k ρ σ hf ha
    change Scoped k f ∧ Scoped k g at hf
    change (SEval I J ρ f → SEval I J ρ g) ↔
      (SEval I J σ f → SEval I J σ g)
    have h1 := ihf k ρ σ hf.1 ha
    have h2 := ihg k ρ σ hf.2 ha
    exact ⟨fun h h' => h2.mp (h (h1.mpr h')),
      fun h h' => h2.mpr (h (h1.mp h'))⟩
  | all f ih =>
    intro k ρ σ hf ha
    change Scoped (k + 1) f at hf
    change (∀ x, SEval I J (push x ρ) f) ↔ (∀ x, SEval I J (push x σ) f)
    have hpush (x : X) : ∀ n, n < k + 1 → push x ρ n = push x σ n := by
      intro n hn
      cases n with
      | zero => rfl
      | succ n => exact ha n (Nat.lt_of_succ_lt_succ hn)
    exact ⟨fun h x => (ih (k + 1) (push x ρ) (push x σ) hf (hpush x)).mp (h x),
      fun h x => (ih (k + 1) (push x ρ) (push x σ) hf (hpush x)).mpr (h x)⟩

-- Any two elements in the same automorphism orbit agree on all
-- parameter-free unary formulas (and on sentences).
theorem unary_orbit_indiscernible {X U B : Type}
    (I : U → X → Prop) (J : B → X → X → Prop) (s : X → X)
    (hi : Function.Injective s) (hs : Function.Surjective s)
    (hu : ∀ u x, I u x ↔ I u (s x))
    (hb : ∀ b x y, J b x y ↔ J b (s x) (s y))
    (f : SFormula U B) (hf : Scoped 1 f) (ρ σ : Nat → X)
    (h0 : σ 0 = s (ρ 0)) : SEval I J ρ f ↔ SEval I J σ f := by
  apply (automorphism_invariance I J s hi hs hu hb f ρ).trans
  apply scoped_eval_agree I J f 1 _ _ hf
  intro n hn
  have hn0 : n = 0 := by omega
  subst n
  exact h0.symm

-- Explicit involution on the original twin object's domain.
def swapRoot (x : Fin 3) : Fin 3 := if x = 0 then 1 else if x = 1 then 0 else 2

theorem swap_involutive (x : Fin 3) : swapRoot (swapRoot x) = x := by
  fin_cases x <;> decide

theorem swap_is_two (x : Fin 3) : swapRoot x = 2 ↔ x = 2 := by
  fin_cases x <;> decide

theorem swap_ne_two (x : Fin 3) : swapRoot x ≠ 2 ↔ x ≠ 2 :=
  not_congr (swap_is_two x)

theorem swap_class (x : Fin 3) : classOf (swapRoot x) = classOf x := by
  fin_cases x <;> decide

-- Reified feature codes, with disjoint object and property sorts.
abbrev Domain := Sum (Fin 3) (Bool → Prop)

inductive URel where
  | obj | feature | sphere | marker | esse | potency

inductive BRel where
  | dependence | parts | distinction | matter | limitation | incidence

def UVal : URel → Domain → Prop
  | .obj, .inl _ => True
  | .feature, .inr _ => True
  | .sphere, .inl x => twin.sphere x
  | .marker, .inl x => twin.marker x
  | .esse, .inl x => twinEsse x
  | .potency, .inl x => noPotency x
  | _, _ => False

def BVal : BRel → Domain → Domain → Prop
  | .dependence, .inl x, .inl y => twin.R x y
  | .parts, .inl x, .inl y => emptyParts x y
  | .distinction, .inl x, .inl y => emptyParts x y
  | .matter, .inl x, .inl y => emptyParts x y
  | .limitation, .inl x, .inl y => emptyParts x y
  | .incidence, .inr p, .inl x => qualitativeH p x
  | _, _, _ => False

def exchange : Domain → Domain
  | .inl x => .inl (swapRoot x)
  | .inr p => .inr p

theorem exchange_involutive (x : Domain) : exchange (exchange x) = x := by
  cases x with
  | inl x => simp only [exchange, swap_involutive]
  | inr p => rfl

theorem exchange_injective : Function.Injective exchange := by
  intro x y h
  calc
    x = exchange (exchange x) := (exchange_involutive x).symm
    _ = exchange (exchange y) := congrArg exchange h
    _ = y := exchange_involutive y

theorem exchange_surjective : Function.Surjective exchange := by
  intro x
  exact ⟨exchange x, exchange_involutive x⟩

theorem exchange_unary (u : URel) (x : Domain) : UVal u x ↔ UVal u (exchange x) := by
  cases u <;> cases x <;>
    simp [UVal, exchange, twin, twinEsse, noPotency, swap_is_two, swap_ne_two]

theorem exchange_binary (b : BRel) (x y : Domain) : BVal b x y ↔ BVal b (exchange x) (exchange y) := by
  cases b <;> cases x <;> cases y <;>
    simp [BVal, exchange, twin, emptyParts, qualitativeH, Pullback, swap_class, swap_is_two, swap_ne_two]

abbrev leftRoot : Domain := .inl 0
abbrev rightRoot : Domain := .inl 1
abbrev commonDependent : Domain := .inl 2

theorem exchange_left : exchange leftRoot = rightRoot := by rfl

theorem exchange_right : exchange rightRoot = leftRoot := by rfl

theorem exchange_dependent : exchange commonDependent = commonDependent := by rfl

theorem roots_distinct : leftRoot ≠ rightRoot := by
  intro h
  have h' : (0 : Fin 3) = 1 := Sum.inl.inj h
  exact (by decide : (0 : Fin 3) ≠ 1) h'

-- Universal over syntax in the metatheory, not a second-order claim
-- of the object language. The union encoding includes sort predicates,
-- so this covers sorted quantification as well as ordinary quantification.
theorem twin_unary_indiscernible (f : SFormula URel BRel) (hf : Scoped 1 f)
    (ρ σ : Nat → Domain) (hρ : ρ 0 = leftRoot) (hσ : σ 0 = rightRoot) :
    SEval UVal BVal ρ f ↔ SEval UVal BVal σ f := by
  apply unary_orbit_indiscernible UVal BVal exchange exchange_injective exchange_surjective
    exchange_unary exchange_binary f hf ρ σ
  rw [hρ, hσ, exchange_left]

-- Fixed parameters (e.g. the common dependent or any feature code) are
-- permitted; other parameters must move with the automorphism.
theorem twin_fixed_parameters (f : SFormula URel BRel) (ρ : Nat → Domain)
    (hfix : ∀ n, exchange (ρ n) = ρ n) :
    SEval UVal BVal (push leftRoot ρ) f ↔ SEval UVal BVal (push rightRoot ρ) f := by
  have h := automorphism_invariance UVal BVal exchange exchange_injective exchange_surjective
    exchange_unary exchange_binary f (push leftRoot ρ)
  rw [push_map exchange leftRoot ρ, exchange_left] at h
  have he : (fun n => exchange (ρ n)) = ρ := funext hfix
  rw [he] at h
  exact h

-- A non-fixed parameter DOES distinguish the objects by equality.
theorem nonfixed_parameter_distinguishes :
    SEval UVal BVal (push leftRoot (fun _ => leftRoot)) (.equal 0 1) ∧
      ¬ SEval UVal BVal (push rightRoot (fun _ => leftRoot)) (.equal 0 1) := by
  change leftRoot = leftRoot ∧ ¬ (rightRoot = leftRoot)
  exact ⟨rfl, fun h => roots_distinct h.symm⟩

-- Weak discernibility is a different notion: inequality itself is a
-- symmetric irreflexive relation. It is not defeated by this audit.
theorem inequality_weakly_discerns :
    ¬ SEval UVal BVal (push leftRoot (fun _ => rightRoot)) (.equal 0 1) ∧
    SEval UVal BVal (fun _ => leftRoot) (.equal 0 1) := by
  change ¬ (leftRoot = rightRoot) ∧ leftRoot = leftRoot
  exact ⟨roots_distinct, rfl⟩

-- Main result combines the previous base and richness conditions with
-- structural indiscernibility in this expanded first-order language.
theorem pure_esse_structural_counterexample :
    EsseBase twin twinEsse noPotency emptyParts emptyParts emptyParts emptyParts ∧
    BooleanClosed qualitativeH ∧ Extensional qualitativeH ∧
    InvariantComplete qualitativeH (fun x y => classOf x = classOf y) ∧
    UVal .esse leftRoot ∧ UVal .esse rightRoot ∧ leftRoot ≠ rightRoot ∧
    (∀ f : SFormula URel BRel, Scoped 1 f →
      ∀ ρ σ : Nat → Domain, ρ 0 = leftRoot → σ 0 = rightRoot →
        (SEval UVal BVal ρ f ↔ SEval UVal BVal σ f)) := by
  refine ⟨twin_esse_base, qualitative_complete.1, qualitative_complete.2.1,
    qualitative_complete.2.2, ?_, ?_, roots_distinct, twin_unary_indiscernible⟩
  · exact (by decide : (0 : Fin 3) ≠ 2)
  · exact (by decide : (1 : Fin 3) ≠ 2)

end StructuralIndiscernibilityAudit
end OIT

#check OIT.StructuralIndiscernibilityAudit.automorphism_invariance
#check OIT.StructuralIndiscernibilityAudit.unary_orbit_indiscernible
#check OIT.StructuralIndiscernibilityAudit.twin_unary_indiscernible
#check OIT.StructuralIndiscernibilityAudit.twin_fixed_parameters
#check OIT.StructuralIndiscernibilityAudit.pure_esse_structural_counterexample
#print axioms OIT.StructuralIndiscernibilityAudit.automorphism_invariance
#print axioms OIT.StructuralIndiscernibilityAudit.scoped_eval_agree
#print axioms OIT.StructuralIndiscernibilityAudit.unary_orbit_indiscernible
#print axioms OIT.StructuralIndiscernibilityAudit.swap_involutive
#print axioms OIT.StructuralIndiscernibilityAudit.swap_is_two
#print axioms OIT.StructuralIndiscernibilityAudit.swap_ne_two
#print axioms OIT.StructuralIndiscernibilityAudit.swap_class
#print axioms OIT.StructuralIndiscernibilityAudit.exchange_involutive
#print axioms OIT.StructuralIndiscernibilityAudit.exchange_injective
#print axioms OIT.StructuralIndiscernibilityAudit.exchange_surjective
#print axioms OIT.StructuralIndiscernibilityAudit.exchange_unary
#print axioms OIT.StructuralIndiscernibilityAudit.exchange_binary
#print axioms OIT.StructuralIndiscernibilityAudit.exchange_left
#print axioms OIT.StructuralIndiscernibilityAudit.exchange_right
#print axioms OIT.StructuralIndiscernibilityAudit.exchange_dependent
#print axioms OIT.StructuralIndiscernibilityAudit.roots_distinct
#print axioms OIT.StructuralIndiscernibilityAudit.twin_unary_indiscernible
#print axioms OIT.StructuralIndiscernibilityAudit.twin_fixed_parameters
#print axioms OIT.StructuralIndiscernibilityAudit.nonfixed_parameter_distinguishes
#print axioms OIT.StructuralIndiscernibilityAudit.inequality_weakly_discerns
#print axioms OIT.StructuralIndiscernibilityAudit.pure_esse_structural_counterexample

/-! Identity grounding audit. The object domain and the fact domain are
separate. A grounding edge is a stipulated interpretation, not a proof of
its metaphysical adequacy. No claim of exhaustive metaphysical alternatives
is made. WellFounded is a metatheoretic condition, not a FOL sentence. -/
namespace OIT
namespace IdentityGroundingAudit

open IndividuationAudit
open ThomisticAudit
open StructuralIndiscernibilityAudit
open SimplicityTest

-- A primitive symmetric irreflexive relation on the two roots. This is
-- not defined as general inequality, but its extension is stipulated.
def Weak (x y : Domain) : Prop :=
  (x = leftRoot ∧ y = rightRoot) ∨ (x = rightRoot ∧ y = leftRoot)

theorem weak_symmetric (x y : Domain) : Weak x y ↔ Weak y x := by
  constructor <;> rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
  · exact Or.inr ⟨hy, hx⟩
  · exact Or.inl ⟨hy, hx⟩
  · exact Or.inr ⟨hy, hx⟩
  · exact Or.inl ⟨hy, hx⟩

theorem weak_irrefl (x : Domain) : ¬ Weak x x := by
  rintro (⟨h₀, h₁⟩ | ⟨h₁, h₀⟩)
  · exact roots_distinct (h₀.symm.trans h₁)
  · exact roots_distinct (h₀.symm.trans h₁)

theorem weak_pair : Weak leftRoot rightRoot := Or.inl ⟨rfl, rfl⟩

theorem weak_exchange_forward (x y : Domain) (h : Weak x y) :
    Weak (exchange x) (exchange y) := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inr ⟨(congrArg exchange hx).trans exchange_left, (congrArg exchange hy).trans exchange_right⟩
  · exact Or.inl ⟨(congrArg exchange hx).trans exchange_right, (congrArg exchange hy).trans exchange_left⟩

theorem weak_exchange (x y : Domain) : Weak x y ↔ Weak (exchange x) (exchange y) := by
  constructor
  · exact weak_exchange_forward x y
  · intro h
    have hh := weak_exchange_forward (exchange x) (exchange y) h
    rw [exchange_involutive, exchange_involutive] at hh
    exact hh

-- Extend the previous first-order signature by the extra binary symbol.
def ExpandedB : Sum BRel Unit → Domain → Domain → Prop
  | .inl b => BVal b
  | .inr _ => Weak

theorem expanded_exchange (b : Sum BRel Unit) (x y : Domain) :
    ExpandedB b x y ↔ ExpandedB b (exchange x) (exchange y) := by
  cases b with
  | inl b => exact exchange_binary b x y
  | inr b => exact weak_exchange x y

theorem weak_and_unary_indiscernible :
    leftRoot ≠ rightRoot ∧ Weak leftRoot rightRoot ∧ (∀ x, ¬ Weak x x) ∧
    (∀ f : SFormula URel (Sum BRel Unit), Scoped 1 f →
      ∀ ρ σ : Nat → Domain, ρ 0 = leftRoot → σ 0 = rightRoot →
      (SEval UVal ExpandedB ρ f ↔ SEval UVal ExpandedB σ f)) := by
  refine ⟨roots_distinct, weak_pair, weak_irrefl, ?_⟩
  intro f hf ρ σ hρ hσ
  apply unary_orbit_indiscernible UVal ExpandedB exchange exchange_injective
    exchange_surjective exchange_unary expanded_exchange f hf ρ σ
  rw [hρ, hσ, exchange_left]

-- Grounding is represented in a different domain of facts. δ codes the
-- distinction to be explained. G identifies an alleged explanatory fact.
def IdentityDemand {X : Type} (m : Model) (E : X → Prop)
    (δ : X → X → m.D) (G : m.D → X → X → Prop) : Prop :=
  ∀ x y, E x → E y → x ≠ y → ∃ g, G g x y ∧ m.R g (δ x y)

def DifferenceFacts {X : Type} (m : Model) (E : X → Prop)
    (δ : X → X → m.D) (d : m.D) : Prop :=
  ∃ x y, E x ∧ E y ∧ x ≠ y ∧ δ x y = d

theorem identity_demand_implies_level {X : Type} (m : Model) (E : X → Prop)
    (δ : X → X → m.D) (G : m.D → X → X → Prop)
    (h : IdentityDemand m E δ G) : LevelDemand m (DifferenceFacts m E δ) := by
  intro d hd
  obtain ⟨x, y, hx, hy, hne, hδ⟩ := hd
  obtain ⟨g, _, hg⟩ := h x y hx hy hne
  exact ⟨g, hδ ▸ hg⟩

-- The skeleton excludes self-grounding and a two-edge grounding circle.
theorem no_self_ground (m : Model) (h : Skeleton m) (d : m.D) : ¬ m.R d d := h.1 d

theorem no_mutual_ground (m : Model) (h : Skeleton m) (d g : m.D)
    (hgd : m.R g d) (hdg : m.R d g) : False :=
  h.1 d (h.2.1 d g d hdg hgd)

-- For a demand at one level, either it closes under another demanded
-- predecessor, or some demanded fact has a predecessor outside that level.
-- The latter is only a level crossing, not necessarily a final foundation.
theorem closure_or_level_exit (m : Model) (N : m.D → Prop)
    (h : LevelDemand m N) :
    ClosedDemand m N ∨ ∃ d g, N d ∧ ¬ N g ∧ m.R g d := by
  classical
  by_cases hc : ClosedDemand m N
  · exact Or.inl hc
  · right
    by_contra he
    apply hc
    intro d hd
    obtain ⟨g, hg⟩ := h d hd
    have hn : N g := by
      by_contra hng
      exact he ⟨d, g, hd, hng, hg⟩
    exact ⟨g, hn, hg⟩

theorem regress_or_level_exit (m : Model) (N : m.D → Prop)
    (h : LevelDemand m N) (hne : ∃ d, N d) :
    Extension.HasRegress m ∨ ∃ d g, N d ∧ ¬ N g ∧ m.R g d := by
  rcases closure_or_level_exit m N h with hc | he
  · exact Or.inl (closed_demand_regress m N hc hne)
  · exact Or.inr he

-- With a well-founded transitive explanation relation, every fact has
-- an underived ancestor (or is itself underived).
theorem terminal_ancestor (m : Model) (hs : Skeleton m) (hw : WellFounded m.R)
    (d : m.D) : ∃ g, ¬ Derived m g ∧ (g = d ∨ m.R g d) := by
  classical
  refine hw.induction (C := fun z => ∃ g, ¬ Derived m g ∧ (g = z ∨ m.R g z)) d ?_
  intro z ih
  by_cases hz : Derived m z
  · obtain ⟨e, he⟩ := hz
    obtain ⟨g, hg, hge⟩ := ih e he
    refine ⟨g, hg, Or.inr ?_⟩
    rcases hge with hge | hge
    · exact hge.symm ▸ he
    · exact hs.2.1 g e z hge he
  · exact ⟨z, hz, Or.inl rfl⟩

theorem demanded_terminal_outside (m : Model) (N : m.D → Prop)
    (hs : Skeleton m) (hw : WellFounded m.R) (h : LevelDemand m N)
    (d : m.D) (hd : N d) : ∃ g, ¬ N g ∧ ¬ Derived m g ∧ m.R g d := by
  obtain ⟨g, hg, hgd⟩ := terminal_ancestor m hs hw d
  have hn : ¬ N g := fun hng => hg (h g hng)
  rcases hgd with heq | hr
  · exact (hn (heq.symm ▸ hd)).elim
  · exact ⟨g, hn, hg, hr⟩

-- If ALL demanded grounds must themselves be demanded, existence of one
-- distinct pure-esse pair is impossible under well-foundedness. This is
-- conditional on an additional closure principle, not a FOL validity.
theorem closed_identity_demand_unique {X : Type} (m : Model) (E : X → Prop)
    (δ : X → X → m.D) (hw : WellFounded m.R)
    (hc : ClosedDemand m (DifferenceFacts m E δ)) :
    ∀ x y, E x → E y → x = y := by
  classical
  intro x y hx hy
  by_contra hne
  exact closed_demand_incompatible_wf m (DifferenceFacts m E δ) hc hw
    ⟨δ x y, x, y, hx, hy, hne, rfl⟩

-- A concrete two-level fact model. Both directions of the same unordered
-- distinction share the token true. false is a primitive non-distinction
-- fact. Grounding is interpreted, not independently metaphysically proved.
def distinctionToken (_ _ : Fin 3) : pair.D := true

def candidateGround (g : pair.D) (x y : Fin 3) : Prop :=
  g = false ∧ ((x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0))

theorem twin_pair_cases (x y : Fin 3) (hx : twinEsse x) (hy : twinEsse y)
    (hne : x ≠ y) : (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
  fin_cases x <;> fin_cases y <;> simp_all [twinEsse]

theorem candidate_ground_sound (g : pair.D) (x y : Fin 3)
    (h : candidateGround g x y) : twinEsse x ∧ twinEsse y ∧ x ≠ y := by
  rcases h.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> subst x <;> subst y <;>
    simp [twinEsse] <;> decide

theorem candidate_identity_demand : IdentityDemand pair twinEsse distinctionToken candidateGround := by
  intro x y hx hy hne
  exact ⟨false, ⟨rfl, twin_pair_cases x y hx hy hne⟩, ⟨rfl, rfl⟩⟩

theorem candidate_difference_iff (d : pair.D) :
    DifferenceFacts pair twinEsse distinctionToken d ↔ d = true := by
  constructor
  · rintro ⟨x, y, _, _, _, hd⟩
    exact hd.symm
  · intro hd
    exact ⟨0, 1, (by decide : (0 : Fin 3) ≠ 2), (by decide : (1 : Fin 3) ≠ 2), (by decide : (0 : Fin 3) ≠ 1), hd.symm⟩

theorem pair_no_regress : ¬ Extension.HasRegress pair := by
  rintro ⟨f, hf⟩
  have h0 := hf 0
  have h1 := hf 1
  change f 1 = false ∧ f 0 = true at h0
  change f 2 = false ∧ f 1 = true at h1
  exact (by decide : false ≠ true) (h0.1.symm.trans h1.2)

theorem candidate_primitive_ground :
    ¬ DifferenceFacts pair twinEsse distinctionToken false ∧ ¬ Derived pair false := by
  constructor
  · intro h
    exact (by decide : false ≠ true) ((candidate_difference_iff false).mp h)
  · rintro ⟨g, hg⟩
    exact (by decide : false ≠ true) hg.2

theorem candidate_not_closed : ¬ ClosedDemand pair (DifferenceFacts pair twinEsse distinctionToken) := by
  intro h
  have ht := (candidate_difference_iff true).mpr rfl
  obtain ⟨g, hg, hr⟩ := h true ht
  exact (by decide : false ≠ true) (hr.1.symm.trans ((candidate_difference_iff g).mp hg))

-- Main countermodel: a demanded numerical distinction has a stipulated
-- grounding fact, with neither a grounding cycle nor an infinite regress.
-- The explanation terminates in a primitive fact OUTSIDE DifferenceFacts.
-- This is not a demonstration that the primitive fact explains identity
-- in the intended metaphysical sense.
theorem finite_identity_grounding_candidate :
    EsseBase twin twinEsse noPotency emptyParts emptyParts emptyParts emptyParts ∧
    ¬ ExactlyOne twin twinEsse ∧ Basis pair ∧
    IdentityDemand pair twinEsse distinctionToken candidateGround ∧
    ¬ Extension.HasRegress pair ∧
    ¬ ClosedDemand pair (DifferenceFacts pair twinEsse distinctionToken) ∧
    (¬ DifferenceFacts pair twinEsse distinctionToken false ∧ ¬ Derived pair false) := by
  exact ⟨twin_esse_base, twin_not_unique, pair_basis, candidate_identity_demand,
    pair_no_regress, candidate_not_closed, candidate_primitive_ground⟩

end IdentityGroundingAudit
end OIT

#check OIT.IdentityGroundingAudit.weak_and_unary_indiscernible
#check OIT.IdentityGroundingAudit.regress_or_level_exit
#check OIT.IdentityGroundingAudit.demanded_terminal_outside
#check OIT.IdentityGroundingAudit.closed_identity_demand_unique
#check OIT.IdentityGroundingAudit.finite_identity_grounding_candidate

#print axioms OIT.IdentityGroundingAudit.weak_symmetric
#print axioms OIT.IdentityGroundingAudit.weak_irrefl
#print axioms OIT.IdentityGroundingAudit.weak_pair
#print axioms OIT.IdentityGroundingAudit.weak_exchange_forward
#print axioms OIT.IdentityGroundingAudit.weak_exchange
#print axioms OIT.IdentityGroundingAudit.expanded_exchange
#print axioms OIT.IdentityGroundingAudit.weak_and_unary_indiscernible
#print axioms OIT.IdentityGroundingAudit.identity_demand_implies_level
#print axioms OIT.IdentityGroundingAudit.no_self_ground
#print axioms OIT.IdentityGroundingAudit.no_mutual_ground
#print axioms OIT.IdentityGroundingAudit.closure_or_level_exit
#print axioms OIT.IdentityGroundingAudit.regress_or_level_exit
#print axioms OIT.IdentityGroundingAudit.terminal_ancestor
#print axioms OIT.IdentityGroundingAudit.demanded_terminal_outside
#print axioms OIT.IdentityGroundingAudit.closed_identity_demand_unique
#print axioms OIT.IdentityGroundingAudit.twin_pair_cases
#print axioms OIT.IdentityGroundingAudit.candidate_ground_sound
#print axioms OIT.IdentityGroundingAudit.candidate_identity_demand
#print axioms OIT.IdentityGroundingAudit.candidate_difference_iff
#print axioms OIT.IdentityGroundingAudit.pair_no_regress
#print axioms OIT.IdentityGroundingAudit.candidate_primitive_ground
#print axioms OIT.IdentityGroundingAudit.candidate_not_closed
#print axioms OIT.IdentityGroundingAudit.finite_identity_grounding_candidate

/-! Grounding adequacy audit.
Soundness is not an explanation. Separately impose a qualitative
factorization condition: the proposed explanatory relation cannot
inspect object identities beyond their qualitative profiles.
This is an explicit additional criterion, not a theorem of metaphysics.
The quantification over interpretations and classification functions is
metatheoretic; the fixed-profile invariance condition is many-sorted FOL.
-/
namespace OIT
namespace GroundingAdequacyAudit

open ThomisticAudit SimplicityTest PropertyCompletenessAudit
open IdentityGroundingAudit StructuralIndiscernibilityAudit

-- Soundness of a proposed distinction witness, without any claim of
-- explanatory priority or metaphysical necessity.
def GroundSound {X F : Type} (E : X → Prop) (G : F → X → X → Prop) : Prop :=
  ∀ g x y, G g x y → E x ∧ E y ∧ x ≠ y

-- Demand for a witness, not yet a grounding edge.
def GroundTotal {X F : Type} (E : X → Prop) (G : F → X → X → Prop) : Prop :=
  ∀ x y, E x → E y → x ≠ y → ∃ g, G g x y

-- The witness code is fixed. Replacing either object by another object
-- of the same qualitative class preserves the proposed explanation.
def ProfileInvariant {X Y F : Type} (q : X → Y) (G : F → X → X → Prop) : Prop :=
  ∀ g x x' y y', q x = q x' → q y = q y' → (G g x y ↔ G g x' y')

def EqualProfiles {X Y : Type} (E : X → Prop) (q : X → Y) : Prop :=
  ∀ x y, E x → E y → q x = q y

def RestrictedInjective {X Y : Type} (E : X → Prop) (q : X → Y) : Prop :=
  ∀ x y, E x → E y → q x = q y → x = y

-- Grounding an actual difference by a profile-invariant sound witness
-- is impossible when the two qualitative profiles agree.
theorem invariant_sound_separates {X Y F : Type} (E : X → Prop) (q : X → Y)
    (G : F → X → X → Prop) (hs : GroundSound E G) (hi : ProfileInvariant q G)
    (g : F) (x y : X) (hg : G g x y) : q x ≠ q y := by
  intro hq
  have hxx : G g x x := (hi g x x y x rfl hq.symm).mp hg
  exact (hs g x x hxx).2.2 rfl

theorem adequate_total_implies_injective {X Y F : Type} (E : X → Prop) (q : X → Y)
    (G : F → X → X → Prop) (hs : GroundSound E G) (hi : ProfileInvariant q G)
    (ht : GroundTotal E G) : RestrictedInjective E q := by
  classical
  intro x y hx hy hq
  by_contra hn
  obtain ⟨g, hg⟩ := ht x y hx hy hn
  exact invariant_sound_separates E q G hs hi g x y hg hq

-- The converse constructs a witness based on distinct profiles. Soundness
-- here is restricted to the pure-esse objects. To avoid introducing E as
-- a hidden non-qualitative discriminator, require E to respect q.
def ProfileRespects {X Y : Type} (E : X → Prop) (q : X → Y) : Prop :=
  ∀ x y, q x = q y → (E x ↔ E y)

def ProfileGround {X Y : Type} (E : X → Prop) (q : X → Y)
    (_ : Unit) (x y : X) : Prop := E x ∧ E y ∧ q x ≠ q y

theorem profile_ground_sound {X Y : Type} (E : X → Prop) (q : X → Y) :
    GroundSound E (ProfileGround E q) := by
  intro g x y h
  exact ⟨h.1, h.2.1, fun he => h.2.2 (congrArg q he)⟩

theorem profile_ground_invariant {X Y : Type} (E : X → Prop) (q : X → Y)
    (hr : ProfileRespects E q) : ProfileInvariant q (ProfileGround E q) := by
  intro g x x' y y' hx hy
  constructor
  · intro h
    exact ⟨(hr x x' hx).mp h.1, (hr y y' hy).mp h.2.1,
      fun he => h.2.2 (hx.trans (he.trans hy.symm))⟩
  · intro h
    exact ⟨(hr x x' hx).mpr h.1, (hr y y' hy).mpr h.2.1,
      fun he => h.2.2 (hx.symm.trans (he.trans hy))⟩

theorem profile_ground_total {X Y : Type} (E : X → Prop) (q : X → Y)
    (hi : RestrictedInjective E q) : GroundTotal E (ProfileGround E q) := by
  intro x y hx hy hn
  exact ⟨(), hx, hy, fun he => hn (hi x y hx hy he)⟩

theorem adequate_witness_iff_injective {X Y : Type} (E : X → Prop) (q : X → Y)
    (hr : ProfileRespects E q) :
    (∃ G : Unit → X → X → Prop, GroundSound E G ∧ ProfileInvariant q G ∧ GroundTotal E G) ↔
      RestrictedInjective E q := by
  constructor
  · rintro ⟨G, hs, hi, ht⟩
    exact adequate_total_implies_injective E q G hs hi ht
  · intro hi
    exact ⟨ProfileGround E q, profile_ground_sound E q, profile_ground_invariant E q hr,
      profile_ground_total E q hi⟩

theorem equal_profiles_injective_iff_unique (m : Model) {Y : Type}
    (E : m.D → Prop) (q : m.D → Y) (he : EqualProfiles E q) :
    RestrictedInjective E q ↔ AtMostOne m E := by
  constructor
  · intro hi x y hx hy
    exact hi x y hx hy (he x y hx hy)
  · intro hu x y hx hy _
    exact hu x y hx hy

-- This is the precise conditional equivalence; it does not independently
-- justify the profile-invariance requirement.
theorem adequate_witness_iff_unique (m : Model) {Y : Type}
    (E : m.D → Prop) (q : m.D → Y) (hr : ProfileRespects E q)
    (he : EqualProfiles E q) :
    (∃ G : Unit → m.D → m.D → Prop, GroundSound E G ∧ ProfileInvariant q G ∧ GroundTotal E G) ↔
      AtMostOne m E :=
  (adequate_witness_iff_injective E q hr).trans (equal_profiles_injective_iff_unique m E q he)

-- Requiring soundness and totality alone always admits a witness whose
-- extension is simply the numerical difference it was supposed to explain.
def IdentityProxy {X : Type} (E : X → Prop) (_ : Unit) (x y : X) : Prop :=
  E x ∧ E y ∧ x ≠ y

theorem identity_proxy_sound_total {X : Type} (E : X → Prop) :
    GroundSound E (IdentityProxy E) ∧ GroundTotal E (IdentityProxy E) := by
  exact ⟨fun _ _ _ h => h, fun x y hx hy hn => ⟨(), hx, hy, hn⟩⟩

-- Audit the earlier candidate, not just a newly constructed proxy.
theorem candidate_proxy_iff (x y : Fin 3) :
    candidateGround false x y ↔ twinEsse x ∧ twinEsse y ∧ x ≠ y := by
  constructor
  · exact candidate_ground_sound false x y
  · rintro ⟨hx, hy, hn⟩
    exact ⟨rfl, twin_pair_cases x y hx hy hn⟩

theorem candidate_sound_total :
    GroundSound twinEsse candidateGround ∧ GroundTotal twinEsse candidateGround := by
  constructor
  · exact candidate_ground_sound
  · intro x y hx hy hn
    exact ⟨false, (candidate_proxy_iff x y).mpr ⟨hx, hy, hn⟩⟩

theorem candidate_not_profile_invariant : ¬ ProfileInvariant classOf candidateGround := by
  intro hi
  have hg : candidateGround false 0 1 := ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  have hq : classOf (1 : Fin 3) = classOf (0 : Fin 3) := by rfl
  have h00 := (hi false 0 0 1 0 rfl hq).mp hg
  exact (candidate_ground_sound false 0 0 h00).2.2 rfl

theorem twin_no_adequate_witness :
    ¬ ∃ (F : Type) (G : F → Fin 3 → Fin 3 → Prop),
      GroundSound twinEsse G ∧ ProfileInvariant classOf G ∧ GroundTotal twinEsse G := by
  rintro ⟨F, G, hs, hi, ht⟩
  have hj := adequate_total_implies_injective twinEsse classOf G hs hi ht
  have he : (0 : Fin 3) = 1 := hj 0 1 (by decide : (0 : Fin 3) ≠ 2)
    (by decide : (1 : Fin 3) ≠ 2) (by rfl)
  exact (by decide : (0 : Fin 3) ≠ 1) he

-- The grounding edge requirement does not rescue a witness under the
-- same soundness and invariance assumptions.
theorem no_adequate_identity_demand {X Y : Type} (m : Model) (E : X → Prop)
    (q : X → Y) (δ : X → X → m.D) (G : m.D → X → X → Prop)
    (hs : GroundSound E G) (hi : ProfileInvariant q G)
    (hd : IdentityDemand m E δ G) : RestrictedInjective E q := by
  apply adequate_total_implies_injective E q G hs hi
  intro x y hx hy hn
  obtain ⟨g, hg, _⟩ := hd x y hx hy hn
  exact ⟨g, hg⟩

-- Invariance under simultaneous exchange is weaker than independent
-- profile substitution: weak discernibility remains possible.
theorem weak_not_profile_substitution :
    (∀ x y : Domain, Weak x y ↔ Weak (exchange x) (exchange y)) ∧
      ¬ (Weak leftRoot rightRoot ↔ Weak leftRoot leftRoot) := by
  exact ⟨weak_exchange, fun h => weak_irrefl leftRoot (h.mp weak_pair)⟩

-- No unary formula with only fixed parameters can supply a directional
-- separator. This includes the expanded language containing Weak.
theorem no_fixed_formula_separator (f : SFormula URel (Sum BRel Unit))
    (ρ : Nat → Domain) (hfix : ∀ n, exchange (ρ n) = ρ n) :
    ¬ (SEval UVal ExpandedB (DyadicV4.push leftRoot ρ) f ∧
      ¬ SEval UVal ExpandedB (DyadicV4.push rightRoot ρ) f) := by
  have h := automorphism_invariance UVal ExpandedB exchange exchange_injective
    exchange_surjective exchange_unary expanded_exchange f (DyadicV4.push leftRoot ρ)
  rw [DyadicV4.push_map exchange leftRoot ρ, exchange_left] at h
  have he : (fun n => exchange (ρ n)) = ρ := funext hfix
  rw [he] at h
  intro hh
  exact hh.2 (h.mp hh.1)

-- Main result: the earlier finite grounding candidate survives the
-- weak witness test but fails the explicit qualitative adequacy test.
theorem finite_grounding_adequacy_gap :
    EsseBase twin twinEsse noPotency emptyParts emptyParts emptyParts emptyParts ∧
      ¬ ExactlyOne twin twinEsse ∧
      IdentityDemand pair twinEsse distinctionToken candidateGround ∧
      ¬ Extension.HasRegress pair ∧
      GroundSound twinEsse candidateGround ∧ GroundTotal twinEsse candidateGround ∧
      ¬ ProfileInvariant classOf candidateGround ∧
      (¬ ∃ (F : Type) (G : F → Fin 3 → Fin 3 → Prop),
        GroundSound twinEsse G ∧ ProfileInvariant classOf G ∧ GroundTotal twinEsse G) := by
  exact ⟨twin_esse_base, twin_not_unique, candidate_identity_demand, pair_no_regress,
    candidate_sound_total.1, candidate_sound_total.2, candidate_not_profile_invariant,
    twin_no_adequate_witness⟩

end GroundingAdequacyAudit
end OIT

#check OIT.GroundingAdequacyAudit.adequate_witness_iff_injective
#check OIT.GroundingAdequacyAudit.adequate_witness_iff_unique
#check OIT.GroundingAdequacyAudit.candidate_proxy_iff
#check OIT.GroundingAdequacyAudit.twin_no_adequate_witness
#check OIT.GroundingAdequacyAudit.no_fixed_formula_separator
#check OIT.GroundingAdequacyAudit.finite_grounding_adequacy_gap

#print axioms OIT.GroundingAdequacyAudit.invariant_sound_separates
#print axioms OIT.GroundingAdequacyAudit.adequate_total_implies_injective
#print axioms OIT.GroundingAdequacyAudit.profile_ground_sound
#print axioms OIT.GroundingAdequacyAudit.profile_ground_invariant
#print axioms OIT.GroundingAdequacyAudit.profile_ground_total
#print axioms OIT.GroundingAdequacyAudit.adequate_witness_iff_injective
#print axioms OIT.GroundingAdequacyAudit.equal_profiles_injective_iff_unique
#print axioms OIT.GroundingAdequacyAudit.adequate_witness_iff_unique
#print axioms OIT.GroundingAdequacyAudit.identity_proxy_sound_total
#print axioms OIT.GroundingAdequacyAudit.candidate_proxy_iff
#print axioms OIT.GroundingAdequacyAudit.candidate_sound_total
#print axioms OIT.GroundingAdequacyAudit.candidate_not_profile_invariant
#print axioms OIT.GroundingAdequacyAudit.twin_no_adequate_witness
#print axioms OIT.GroundingAdequacyAudit.no_adequate_identity_demand
#print axioms OIT.GroundingAdequacyAudit.weak_not_profile_substitution
#print axioms OIT.GroundingAdequacyAudit.no_fixed_formula_separator
#print axioms OIT.GroundingAdequacyAudit.finite_grounding_adequacy_gap

/-! Relational grounding audit. A witness may depend on a pair jointly,
without depending only on the two individual qualitative profiles.
Equivariance under selected symmetries is weaker than independent
profile substitution. All adequacy claims here are formal, not claims
about the metaphysical priority of a primitive relation. -/
namespace OIT
namespace RelationalGroundingAudit

open GroundingAdequacyAudit IdentityGroundingAudit
open ThomisticAudit SimplicityTest PropertyCompletenessAudit
open StructuralIndiscernibilityAudit

-- The witness code is fixed; both objects move simultaneously.
def JointInvariant {X F : Type} (s : X → X) (G : F → X → X → Prop) : Prop :=
  ∀ g x y, G g x y ↔ G g (s x) (s y)

theorem profile_implies_joint {X Y F : Type} (q : X → Y) (s : X → X)
    (G : F → X → X → Prop) (hq : ∀ x, q (s x) = q x)
    (hi : ProfileInvariant q G) : JointInvariant s G := by
  intro g x y
  exact hi g x (s x) y (s y) (hq x).symm (hq y).symm

-- The aggregate of a sound and total witness family is always the
-- restricted numerical difference relation, regardless of its syntax.
theorem aggregate_iff_difference {X F : Type} (E : X → Prop)
    (G : F → X → X → Prop) (hs : GroundSound E G) (ht : GroundTotal E G)
    (x y : X) : (∃ g, G g x y) ↔ E x ∧ E y ∧ x ≠ y := by
  constructor
  · rintro ⟨g, hg⟩
    exact hs g x y hg
  · rintro ⟨hx, hy, hn⟩
    exact ht x y hx hy hn

theorem single_witness_collapse {X : Type} (E : X → Prop)
    (G : Unit → X → X → Prop) (hs : GroundSound E G) (ht : GroundTotal E G)
    (x y : X) : G () x y ↔ E x ∧ E y ∧ x ≠ y := by
  constructor
  · exact hs () x y
  · rintro ⟨hx, hy, hn⟩
    obtain ⟨g, hg⟩ := ht x y hx hy hn
    cases g
    exact hg

-- Soundness is compatible with exchange invariance for the earlier
-- finite fact-grounding candidate. It does not ensure profile substitution.
theorem candidate_joint : JointInvariant swapRoot candidateGround := by
  intro g x y
  cases g <;> fin_cases x <;> fin_cases y <;> simp [candidateGround, swapRoot] <;> decide

theorem twin_relational_candidate :
    EsseBase twin twinEsse noPotency emptyParts emptyParts emptyParts emptyParts ∧
      ¬ ExactlyOne twin twinEsse ∧
      GroundSound twinEsse candidateGround ∧ GroundTotal twinEsse candidateGround ∧
      JointInvariant swapRoot candidateGround ∧
      ¬ ProfileInvariant classOf candidateGround ∧
      IdentityDemand pair twinEsse distinctionToken candidateGround ∧
      ¬ Extension.HasRegress pair := by
  exact ⟨twin_esse_base, twin_not_unique, candidate_sound_total.1,
    candidate_sound_total.2, candidate_joint, candidate_not_profile_invariant,
    candidate_identity_demand, pair_no_regress⟩

-- Auxiliary four-object relational structure. All objects have the same
-- individual profile, and all belong to E. Two witness codes split the
-- off-diagonal pairs into two proper subrelations. This example is not
-- asserted to satisfy EsseBase or a fact-grounding relation.
abbrev Grid := Bool × Bool

def allE (_ : Grid) : Prop := True

def sameProfile (_ : Grid) : Unit := ()

def splitGround (g : Bool) (x y : Grid) : Prop :=
  if g then x.1 ≠ y.1 else x.1 = y.1 ∧ x.2 ≠ y.2

def altGround (g : Bool) (x y : Grid) : Prop :=
  if g then x.2 ≠ y.2 else x.2 = y.2 ∧ x.1 ≠ y.1

def flipFirst (x : Grid) : Grid := (!x.1, x.2)

def flipSecond (x : Grid) : Grid := (x.1, !x.2)

theorem split_sound : GroundSound allE splitGround := by
  intro g x y hg
  refine ⟨trivial, trivial, ?_⟩
  intro he
  subst y
  cases g <;> simpa [splitGround] using hg

theorem split_total : GroundTotal allE splitGround := by
  intro x y _ _ hn
  by_cases h : x.1 = y.1
  · have h2 : x.2 ≠ y.2 := fun h2 => hn (Prod.ext h h2)
    exact ⟨false, by simp [splitGround, h, h2]⟩
  · exact ⟨true, by simp [splitGround, h]⟩

theorem alt_sound : GroundSound allE altGround := by
  intro g x y hg
  refine ⟨trivial, trivial, ?_⟩
  intro he
  subst y
  cases g <;> simpa [altGround] using hg

theorem alt_total : GroundTotal allE altGround := by
  intro x y _ _ hn
  by_cases h : x.2 = y.2
  · have h1 : x.1 ≠ y.1 := fun h1 => hn (Prod.ext h1 h)
    exact ⟨false, by simp [altGround, h, h1]⟩
  · exact ⟨true, by simp [altGround, h]⟩

theorem flip_first_involutive (x : Grid) : flipFirst (flipFirst x) = x := by
  rcases x with ⟨a, b⟩
  cases a <;> rfl

theorem flip_second_involutive (x : Grid) : flipSecond (flipSecond x) = x := by
  rcases x with ⟨a, b⟩
  cases b <;> rfl

theorem split_joint_first : JointInvariant flipFirst splitGround := by
  intro g x y
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  cases g <;> cases a <;> cases b <;> cases c <;> cases d <;> simp [splitGround, flipFirst]

theorem split_joint_second : JointInvariant flipSecond splitGround := by
  intro g x y
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  cases g <;> cases a <;> cases b <;> cases c <;> cases d <;> simp [splitGround, flipSecond]

theorem alt_joint_first : JointInvariant flipFirst altGround := by
  intro g x y
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  cases g <;> cases a <;> cases b <;> cases c <;> cases d <;> simp [altGround, flipFirst]

theorem alt_joint_second : JointInvariant flipSecond altGround := by
  intro g x y
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  cases g <;> cases a <;> cases b <;> cases c <;> cases d <;> simp [altGround, flipSecond]

theorem split_symmetric (g : Bool) (x y : Grid) :
    splitGround g x y ↔ splitGround g y x := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  cases g <;> cases a <;> cases b <;> cases c <;> cases d <;> simp [splitGround]

-- Each witness is nonempty and is a proper subrelation of difference.
theorem split_proper (g : Bool) :
    (∃ x y, splitGround g x y) ∧ (∃ x y, x ≠ y ∧ ¬ splitGround g x y) := by
  cases g
  · exact ⟨⟨(false, false), (false, true), by simp [splitGround]⟩,
      ⟨(false, false), (true, false), by decide, by simp [splitGround]⟩⟩
  · exact ⟨⟨(false, false), (true, false), by simp [splitGround]⟩,
      ⟨(false, false), (false, true), by decide, by simp [splitGround]⟩⟩

theorem split_not_profile : ¬ ProfileInvariant sameProfile splitGround := by
  intro h
  have hp : splitGround false (false, false) (false, true) := by simp [splitGround]
  have hh := (h false (false, false) (false, false) (false, true) (false, false) rfl rfl).mp hp
  exact (split_sound false (false, false) (false, false) hh).2.2 rfl

-- On the same labelled reduct and with the same selected symmetries,
-- the witness extensions are not uniquely specified, even allowing a
-- permutation of the two witness labels.
theorem no_label_relabel (r : Bool → Bool) :
    ¬ (∀ g x y, splitGround g x y ↔ altGround (r g) x y) := by
  intro h
  have h0 := h false (false, false) (false, true)
  have h1 := h false (false, false) (true, true)
  cases hr : r false
  · rw [hr] at h0
    exact (by simp [altGround] : ¬ altGround false (false, false) (false, true))
      (h0.mp (by simp [splitGround]))
  · rw [hr] at h1
    exact (by simp [splitGround] : ¬ splitGround false (false, false) (true, true))
      (h1.mpr (by simp [altGround]))

-- Every grid point can be moved to every other by these flips. The
-- selected symmetries act transitively on individual objects.
theorem grid_transitive (x y : Grid) :
    y = x ∨ y = flipFirst x ∨ y = flipSecond x ∨ y = flipFirst (flipSecond x) := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

-- General obstruction: when an admissible transformation moves a
-- distinct pair to the diagonal, invariance and soundness forbid it.
-- This is the essential reason independent substitution is stronger.
theorem diagonal_transfer_obstruction {X F : Type} (E : X → Prop)
    (G : F → X → X → Prop) (hs : GroundSound E G) (g : F) (x y z : X)
    (h : G g x y → G g z z) : ¬ G g x y := by
  intro hg
  exact (hs g z z (h hg)).2.2 rfl

-- Main auxiliary result. Neither profile equality nor the chosen joint
-- symmetries force a collapse of individual witnesses to inequality.
-- They do not fix which witness interpretation is correct, either.
theorem relational_witness_underdetermination :
    EqualProfiles allE sameProfile ∧
    GroundSound allE splitGround ∧ GroundTotal allE splitGround ∧
    GroundSound allE altGround ∧ GroundTotal allE altGround ∧
    JointInvariant flipFirst splitGround ∧ JointInvariant flipSecond splitGround ∧
    JointInvariant flipFirst altGround ∧ JointInvariant flipSecond altGround ∧
    (∀ g, (∃ x y, splitGround g x y) ∧ (∃ x y, x ≠ y ∧ ¬ splitGround g x y)) ∧
    ¬ ProfileInvariant sameProfile splitGround ∧
    (∀ r : Bool → Bool, ¬ (∀ g x y, splitGround g x y ↔ altGround (r g) x y)) := by
  exact ⟨fun _ _ _ _ => rfl, split_sound, split_total, alt_sound, alt_total,
    split_joint_first, split_joint_second, alt_joint_first, alt_joint_second,
    split_proper, split_not_profile, no_label_relabel⟩

end RelationalGroundingAudit
end OIT

#check OIT.RelationalGroundingAudit.aggregate_iff_difference
#check OIT.RelationalGroundingAudit.single_witness_collapse
#check OIT.RelationalGroundingAudit.twin_relational_candidate
#check OIT.RelationalGroundingAudit.relational_witness_underdetermination

#print axioms OIT.RelationalGroundingAudit.profile_implies_joint
#print axioms OIT.RelationalGroundingAudit.aggregate_iff_difference
#print axioms OIT.RelationalGroundingAudit.single_witness_collapse
#print axioms OIT.RelationalGroundingAudit.candidate_joint
#print axioms OIT.RelationalGroundingAudit.twin_relational_candidate
#print axioms OIT.RelationalGroundingAudit.split_sound
#print axioms OIT.RelationalGroundingAudit.split_total
#print axioms OIT.RelationalGroundingAudit.alt_sound
#print axioms OIT.RelationalGroundingAudit.alt_total
#print axioms OIT.RelationalGroundingAudit.flip_first_involutive
#print axioms OIT.RelationalGroundingAudit.flip_second_involutive
#print axioms OIT.RelationalGroundingAudit.split_joint_first
#print axioms OIT.RelationalGroundingAudit.split_joint_second
#print axioms OIT.RelationalGroundingAudit.alt_joint_first
#print axioms OIT.RelationalGroundingAudit.alt_joint_second
#print axioms OIT.RelationalGroundingAudit.split_symmetric
#print axioms OIT.RelationalGroundingAudit.split_proper
#print axioms OIT.RelationalGroundingAudit.split_not_profile
#print axioms OIT.RelationalGroundingAudit.no_label_relabel
#print axioms OIT.RelationalGroundingAudit.grid_transitive
#print axioms OIT.RelationalGroundingAudit.diagonal_transfer_obstruction
#print axioms OIT.RelationalGroundingAudit.relational_witness_underdetermination

/-! Implicit definability audit. Fixed reduct, distinct expansions.
    This is a counterexample for the stated expansion conditions only,
    not a general nondefinability theorem about metaphysical grounding.
    The two designated flips are not all permutations of the reduct. -/
namespace OIT
namespace ImplicitDefinabilityAudit
open GroundingAdequacyAudit RelationalGroundingAudit
open StructuralIndiscernibilityAudit ThomisticAudit SimplicityTest

def Admissible (G : Bool → Grid → Grid → Prop) : Prop :=
  GroundSound allE G ∧ GroundTotal allE G ∧
  JointInvariant flipFirst G ∧ JointInvariant flipSecond G ∧
  (∀ g x y, G g x y ↔ G g y x) ∧
  (∀ g, (∃ x y, G g x y) ∧ ∃ x y, x ≠ y ∧ ¬ G g x y)

def ImplicitUnique {X F : Type} (A : (F → X → X → Prop) → Prop) : Prop :=
  ∀ G H, A G → A H → ∀ g x y, G g x y ↔ H g x y

def Overlap (G : Bool → Grid → Grid → Prop) : Prop :=
  ∃ x y, G false x y ∧ G true x y

def overlapGround (g : Bool) (x y : Grid) : Prop :=
  if g then x.1 ≠ y.1 else x.2 ≠ y.2

theorem overlap_sound : GroundSound allE overlapGround := by
  intro g x y hg
  refine ⟨trivial, trivial, ?_⟩
  intro he
  subst y
  cases g <;> simpa [overlapGround] using hg

theorem overlap_total : GroundTotal allE overlapGround := by
  intro x y _ _ hn
  by_cases h : x.1 = y.1
  · have h2 : x.2 ≠ y.2 := fun h2 => hn (Prod.ext h h2)
    exact ⟨false, by simp [overlapGround, h2]⟩
  · exact ⟨true, by simp [overlapGround, h]⟩

theorem overlap_joint_first : JointInvariant flipFirst overlapGround := by
  intro g x y
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases g <;> cases a <;> cases b <;> cases c <;> cases d <;> simp [overlapGround, flipFirst]

theorem overlap_joint_second : JointInvariant flipSecond overlapGround := by
  intro g x y
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases g <;> cases a <;> cases b <;> cases c <;> cases d <;> simp [overlapGround, flipSecond]

theorem overlap_symmetric (g : Bool) (x y : Grid) :
    overlapGround g x y ↔ overlapGround g y x := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases g <;> cases a <;> cases b <;> cases c <;> cases d <;> simp [overlapGround]

theorem overlap_proper (g : Bool) :
    (∃ x y, overlapGround g x y) ∧ (∃ x y, x ≠ y ∧ ¬ overlapGround g x y) := by
  cases g
  · exact ⟨⟨(false,false), (false,true), by simp [overlapGround]⟩,
      ⟨(false,false), (true,false), by decide, by simp [overlapGround]⟩⟩
  · exact ⟨⟨(false,false), (true,false), by simp [overlapGround]⟩,
      ⟨(false,false), (false,true), by decide, by simp [overlapGround]⟩⟩

theorem split_admissible : Admissible splitGround :=
  ⟨split_sound, split_total, split_joint_first, split_joint_second, split_symmetric, split_proper⟩

theorem overlap_admissible : Admissible overlapGround :=
  ⟨overlap_sound, overlap_total, overlap_joint_first, overlap_joint_second, overlap_symmetric, overlap_proper⟩

theorem split_no_overlap : ¬ Overlap splitGround := by
  rintro ⟨x,y,hf,ht⟩
  have he : x.1 = y.1 := (show x.1 = y.1 ∧ x.2 ≠ y.2 from hf).1
  exact (show x.1 ≠ y.1 from ht) he

theorem overlap_has_overlap : Overlap overlapGround :=
  ⟨(false,false), (true,true), by simp [overlapGround], by simp [overlapGround]⟩

-- Stronger than a failure of label relabelling: even simultaneous
-- permutations of the object domain and witness codes cannot identify
-- these expansions. Surjectivity of the object map suffices here.
theorem no_expansion_isomorphism (s : Grid → Grid) (r : Bool → Bool)
    (hs : Function.Surjective s) :
    ¬ (∀ g x y, splitGround g x y ↔ overlapGround (r g) (s x) (s y)) := by
  intro h
  obtain ⟨u,v,hu,hv⟩ := overlap_has_overlap
  obtain ⟨x,hx⟩ := hs u
  obtain ⟨y,hy⟩ := hs v
  have hh : ∀ g : Bool, overlapGround (r g) u v := by
    intro g
    cases hg : r g
    · exact hu
    · exact hv
  have hf := (h false x y).mpr (by simpa only [hx,hy] using hh false)
  have ht := (h true x y).mpr (by simpa only [hx,hy] using hh true)
  exact split_no_overlap ⟨x,y,hf,ht⟩

theorem not_implicitly_unique : ¬ ImplicitUnique Admissible := by
  intro h
  have hsame := h splitGround overlapGround split_admissible overlap_admissible
  obtain ⟨x,y,hf,ht⟩ := overlap_has_overlap
  exact split_no_overlap ⟨x,y,(hsame false x y).mpr hf,(hsame true x y).mpr ht⟩

-- A uniform interpretation by formulas in one fixed reduct would
-- entail implicit uniqueness. Formula families are indexed externally
-- by witness codes; the formulas themselves are first-order.
def UniformExplicit {X F U B : Type} (A : (F → X → X → Prop) → Prop)
    (I : U → X → Prop) (J : B → X → X → Prop) : Prop :=
  ∃ φ : F → SFormula U B,
    (∀ g, Scoped 2 (φ g)) ∧
    ∀ G, A G → ∀ g x y, G g x y ↔ SEval I J (fun n => if n = 0 then x else y) (φ g)

theorem explicit_implies_implicit {X F U B : Type} (A : (F → X → X → Prop) → Prop)
    (I : U → X → Prop) (J : B → X → X → Prop)
    (h : UniformExplicit A I J) : ImplicitUnique A := by
  obtain ⟨φ,_,hφ⟩ := h
  intro G H hG hH g x y
  exact (hφ G hG g x y).trans (hφ H hH g x y).symm

theorem no_uniform_explicit {U B : Type} (I : U → Grid → Prop) (J : B → Grid → Grid → Prop) :
    ¬ UniformExplicit Admissible I J := by
  intro h
  exact not_implicitly_unique (explicit_implies_implicit Admissible I J h)

-- A stronger symmetry assumption can remove the freedom exhibited
-- above. Invariance under a family transitive on distinct E-pairs
-- forces every nonempty sound witness to equal restricted difference.
def PairTransitive {X : Type} (E : X → Prop) (S : (X → X) → Prop) : Prop :=
  ∀ x y u v, E x → E y → x ≠ y → E u → E v → u ≠ v →
    ∃ s, S s ∧ s x = u ∧ s y = v

theorem pair_transitive_collapse {X F : Type} (E : X → Prop) (S : (X → X) → Prop)
    (G : F → X → X → Prop) (hs : GroundSound E G)
    (hi : ∀ s, S s → JointInvariant s G) (hp : PairTransitive E S)
    (g : F) (hne : ∃ x y, G g x y) (u v : X) :
    G g u v ↔ E u ∧ E v ∧ u ≠ v := by
  constructor
  · exact hs g u v
  · rintro ⟨hu,hv,hn⟩
    obtain ⟨x,y,hxy⟩ := hne
    obtain ⟨hx,hy,hneq⟩ := hs g x y hxy
    obtain ⟨s,hS,hsx,hsy⟩ := hp x y u v hx hy hneq hu hv hn
    have hh := (hi s hS g x y).mp hxy
    simpa only [hsx,hsy] using hh

-- Integrate the four-object auxiliary example with the OIT skeleton:
-- four roots (some grid point) and a common dependent (none).
abbrev GridDomain := Option Grid
abbrev gridModel : Model where
  D := GridDomain
  R := fun x y => x ≠ none ∧ y = none
  sphere := fun _ => True
  marker := fun y => y = none

def gridEsse (x : GridDomain) : Prop := x ≠ none

def gridNoPotency (_ : GridDomain) : Prop := False

def gridNoParts (_ _ : GridDomain) : Prop := False

def firstRoot : GridDomain := some (false,false)

theorem grid_basis : Basis gridModel := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro x h; exact h.1 h.2
  · intro x y z hxy hyz; exact (hyz.1 hxy.2).elim
  · intro x y h; exact ⟨True.intro,True.intro⟩
  · exact ⟨firstRoot,True.intro⟩
  · exact ⟨none,rfl⟩
  · intro x h; exact ⟨firstRoot,by decide,h⟩

theorem grid_root (x : GridDomain) : Root gridModel x ↔ gridEsse x := by
  constructor
  · intro h he; exact h.2 ⟨firstRoot,by decide,he⟩
  · intro h; exact ⟨True.intro,fun ⟨y,hy⟩ => h hy.2⟩

theorem grid_coverage : BridgeOmega gridModel := by
  intro x hx
  by_cases h : x = none
  · exact ⟨firstRoot,True.intro,((grid_root firstRoot).mpr (by simp [gridEsse, firstRoot])).2,
      Or.inr ⟨by decide,h⟩⟩
  · exact ⟨x,True.intro,((grid_root x).mpr h).2,Or.inl rfl⟩

theorem grid_esse_base : EsseBase gridModel gridEsse gridNoPotency
    gridNoParts gridNoParts gridNoParts gridNoParts := by
  refine ⟨grid_basis,grid_coverage,?_,⟨firstRoot,by simp [gridEsse, firstRoot]⟩,?_,?_,?_⟩
  · exact ⟨fun x h => h,fun x y z h _ => h.elim⟩
  · intro x; exact (grid_root x).symm
  · intro x hx; exact ⟨fun ⟨y,hy⟩ => hy,fun h => h⟩
  · intro x y hx hy; exact ⟨fun h => h,fun h => h,fun h => h⟩

def liftGround (G : Bool → Grid → Grid → Prop) (g : Bool) : GridDomain → GridDomain → Prop
  | some x, some y => G g x y
  | _, _ => False

theorem lift_sound (G : Bool → Grid → Grid → Prop) (hs : GroundSound allE G) :
    GroundSound gridEsse (liftGround G) := by
  intro g x y h
  cases x with
  | none => exact False.elim h
  | some a =>
    cases y with
    | none => exact False.elim h
    | some b =>
      refine ⟨by simp [gridEsse],by simp [gridEsse],?_⟩
      intro he
      exact (hs g a b h).2.2 (Option.some.inj he)

theorem lift_total (G : Bool → Grid → Grid → Prop) (ht : GroundTotal allE G) :
    GroundTotal gridEsse (liftGround G) := by
  intro x y hx hy hn
  cases x with
  | none => exact (hx rfl).elim
  | some a =>
    cases y with
    | none => exact (hy rfl).elim
    | some b =>
      obtain ⟨g,hg⟩ := ht a b trivial trivial (fun he => hn (congrArg some he))
      exact ⟨g,hg⟩

-- The following fixed reduct includes the object dependence skeleton,
-- E, and the empty parts and potency predicates. The witness codes
-- range over Bool. Its two expansions also meet the selected grid
-- conditions on their restrictions to the four roots.
def OITExpansion (G : Bool → GridDomain → GridDomain → Prop) : Prop :=
  GroundSound gridEsse G ∧ GroundTotal gridEsse G ∧
  Admissible (fun g x y => G g (some x) (some y))

theorem lift_admissible (G : Bool → Grid → Grid → Prop) (h : Admissible G) :
    OITExpansion (liftGround G) :=
  ⟨lift_sound G h.1,lift_total G h.2.1,h⟩

theorem oit_expansion_not_implicit : ¬ ImplicitUnique OITExpansion := by
  intro h
  have hh := h (liftGround splitGround) (liftGround overlapGround)
    (lift_admissible splitGround split_admissible) (lift_admissible overlapGround overlap_admissible)
  obtain ⟨x,y,hf,ht⟩ := overlap_has_overlap
  exact split_no_overlap ⟨x,y,(hh false (some x) (some y)).mpr hf,
    (hh true (some x) (some y)).mpr ht⟩

theorem pure_esse_implicit_definability_gap :
    EsseBase gridModel gridEsse gridNoPotency gridNoParts gridNoParts gridNoParts gridNoParts ∧
    OITExpansion (liftGround splitGround) ∧ OITExpansion (liftGround overlapGround) ∧
    ¬ ImplicitUnique OITExpansion :=
  ⟨grid_esse_base,lift_admissible splitGround split_admissible,
    lift_admissible overlapGround overlap_admissible,oit_expansion_not_implicit⟩

end ImplicitDefinabilityAudit
end OIT

#check OIT.ImplicitDefinabilityAudit.not_implicitly_unique
#check OIT.ImplicitDefinabilityAudit.no_expansion_isomorphism
#check OIT.ImplicitDefinabilityAudit.no_uniform_explicit
#check OIT.ImplicitDefinabilityAudit.pair_transitive_collapse
#check OIT.ImplicitDefinabilityAudit.pure_esse_implicit_definability_gap

#print axioms OIT.ImplicitDefinabilityAudit.overlap_sound
#print axioms OIT.ImplicitDefinabilityAudit.overlap_total
#print axioms OIT.ImplicitDefinabilityAudit.overlap_joint_first
#print axioms OIT.ImplicitDefinabilityAudit.overlap_joint_second
#print axioms OIT.ImplicitDefinabilityAudit.overlap_symmetric
#print axioms OIT.ImplicitDefinabilityAudit.overlap_proper
#print axioms OIT.ImplicitDefinabilityAudit.split_admissible
#print axioms OIT.ImplicitDefinabilityAudit.overlap_admissible
#print axioms OIT.ImplicitDefinabilityAudit.split_no_overlap
#print axioms OIT.ImplicitDefinabilityAudit.overlap_has_overlap
#print axioms OIT.ImplicitDefinabilityAudit.no_expansion_isomorphism
#print axioms OIT.ImplicitDefinabilityAudit.not_implicitly_unique
#print axioms OIT.ImplicitDefinabilityAudit.explicit_implies_implicit
#print axioms OIT.ImplicitDefinabilityAudit.no_uniform_explicit
#print axioms OIT.ImplicitDefinabilityAudit.pair_transitive_collapse
#print axioms OIT.ImplicitDefinabilityAudit.grid_basis
#print axioms OIT.ImplicitDefinabilityAudit.grid_root
#print axioms OIT.ImplicitDefinabilityAudit.grid_coverage
#print axioms OIT.ImplicitDefinabilityAudit.grid_esse_base
#print axioms OIT.ImplicitDefinabilityAudit.lift_sound
#print axioms OIT.ImplicitDefinabilityAudit.lift_total
#print axioms OIT.ImplicitDefinabilityAudit.lift_admissible
#print axioms OIT.ImplicitDefinabilityAudit.oit_expansion_not_implicit
#print axioms OIT.ImplicitDefinabilityAudit.pure_esse_implicit_definability_gap

/-! Participation audit. E is a proxy for subsistent esse; P is a
    participation-source relation, not a full historical semantics of creation.
    Coverage concerns non-E recipients only. No uniqueness axiom is assumed. -/
namespace OIT
namespace ParticipationAudit
open SimplicityTest ThomisticAudit

def Receiver (m : Model) (E : m.D → Prop) (x : m.D) : Prop :=
  m.sphere x ∧ ¬ E x

def Sound (m : Model) (E : m.D → Prop) (P : m.D → m.D → Prop) : Prop :=
  ∀ s x, P s x → E s ∧ Receiver m E x ∧ m.R s x

def Total (m : Model) (E : m.D → Prop) (P : m.D → m.D → Prop) : Prop :=
  ∀ x, Receiver m E x → ∃ s, P s x

def Universal (m : Model) (E : m.D → Prop) (P : m.D → m.D → Prop) : Prop :=
  ∀ s x, E s → Receiver m E x → P s x

def CommonSource (m : Model) (E : m.D → Prop) (P : m.D → m.D → Prop) : Prop :=
  ∃ s, E s ∧ ∀ x, Receiver m E x → P s x

def Exclusive (m : Model) (P : m.D → m.D → Prop) : Prop :=
  ∀ s t x, P s x → P t x → s = t

def SharedRecipient (m : Model) (E : m.D → Prop) (P : m.D → m.D → Prop) : Prop :=
  ∀ s t, E s → E t → ∃ x, P s x ∧ P t x

theorem universal_common (m : Model) (E : m.D → Prop) (P : m.D → m.D → Prop)
    (he : ∃ s, E s) (hu : Universal m E P) : CommonSource m E P := by
  obtain ⟨s,hs⟩ := he
  exact ⟨s,hs,fun x hx => hu s x hs hx⟩

theorem common_total (m : Model) (E : m.D → Prop) (P : m.D → m.D → Prop)
    (h : CommonSource m E P) : Total m E P := by
  obtain ⟨s,hs,ha⟩ := h
  exact fun x hx => ⟨s,ha x hx⟩

theorem shared_exclusive_unique (m : Model) (E : m.D → Prop) (P : m.D → m.D → Prop)
    (hh : SharedRecipient m E P) (hx : Exclusive m P) : AtMostOne m E := by
  intro s t hs ht
  obtain ⟨x,h1,h2⟩ := hh s t hs ht
  exact hx s t x h1 h2

theorem unique_exclusive (m : Model) (E : m.D → Prop) (P : m.D → m.D → Prop)
    (hs : Sound m E P) (hu : AtMostOne m E) : Exclusive m P := by
  intro s t x h1 h2
  exact hu s t (hs s x h1).1 (hs t x h2).1

theorem universal_shared (m : Model) (E : m.D → Prop) (P : m.D → m.D → Prop)
    (hu : Universal m E P) (hr : ∃ x, Receiver m E x) : SharedRecipient m E P := by
  obtain ⟨x,hx⟩ := hr
  exact fun s t hs ht => ⟨x,hu s x hs hx,hu t x ht hx⟩

theorem exclusive_iff_unique (m : Model) (E : m.D → Prop) (P : m.D → m.D → Prop)
    (hs : Sound m E P) (hu : Universal m E P) (hr : ∃ x, Receiver m E x) :
    Exclusive m P ↔ AtMostOne m E :=
  ⟨shared_exclusive_unique m E P (universal_shared m E P hu hr),unique_exclusive m E P hs⟩

-- Full universal dependence, including all other roots, is stronger.
def AllOtherSphere (m : Model) (E : m.D → Prop) : Prop :=
  ∃ s, E s ∧ ∀ x, m.sphere x → x ≠ s → m.R s x

theorem all_other_implies_unique (m : Model) (E : m.D → Prop)
    (hr : ∀ x, E x → Root m x) (ha : AllOtherSphere m E) : ExactlyOne m E := by
  classical
  obtain ⟨s,hs,h⟩ := ha
  refine ⟨s,hs,?_⟩
  intro x hx
  by_contra hn
  exact (hr x hx).2 ⟨s,h x (hr x hx).1 hn⟩

theorem unique_and_coverage_all_other (m : Model) (E : m.D → Prop)
    (he : ∀ x, E x ↔ Root m x) (hc : BridgeOmega m) (hu : ExactlyOne m E) :
    AllOtherSphere m E := by
  obtain ⟨s,hs,hall⟩ := hu
  refine ⟨s,hs,?_⟩
  intro x hx hn
  obtain ⟨z,hz,hd,hrel⟩ := hc x hx
  have heq := hall z ((he z).2 ⟨hz,hd⟩)
  subst z
  rcases hrel with h | h
  · exact (hn h.symm).elim
  · exact h

theorem twin_sound : Sound twin twinEsse twin.R := by
  intro s x h
  exact ⟨h.1,⟨True.intro,fun hx => hx h.2⟩,h⟩

theorem twin_universal : Universal twin twinEsse twin.R := by
  classical
  intro s x hs hx
  exact ⟨hs,not_not.mp hx.2⟩

theorem twin_receiver : ∃ x, Receiver twin twinEsse x :=
  ⟨2,True.intro,fun h => h rfl⟩

theorem twin_common : CommonSource twin twinEsse twin.R :=
  universal_common twin twinEsse twin.R ⟨0,(by decide : (0 : Fin 3) ≠ 2)⟩ twin_universal

theorem twin_not_exclusive : ¬ Exclusive twin twin.R := by
  intro h
  exact (by decide : (0 : Fin 3) ≠ 1) (h 0 1 2 ⟨by decide,rfl⟩ ⟨by decide,rfl⟩)

theorem twin_not_all_other : ¬ AllOtherSphere twin twinEsse := by
  intro h
  exact twin_not_unique (all_other_implies_unique twin twinEsse
    (fun x hx => (twin_root x).2 hx) h)

theorem star_sound : Sound star starEsse star.R := by
  intro s x h
  exact ⟨h.1,⟨True.intro,h.2⟩,h⟩

theorem star_universal : Universal star starEsse star.R := by
  intro s x hs hx
  exact ⟨hs,hx.2⟩

theorem star_receiver : ∃ x, Receiver star starEsse x :=
  ⟨1,True.intro,(by decide : (1 : Fin 3) ≠ 0)⟩

theorem star_common : CommonSource star starEsse star.R :=
  universal_common star starEsse star.R ⟨0,rfl⟩ star_universal

theorem participation_uniqueness_independent :
    (¬ ∀ (m : Model) (E K : m.D → Prop) (Q D M L P : m.D → m.D → Prop),
      EsseBase m E K Q D M L → Sound m E P → Universal m E P →
      (∃ x, Receiver m E x) → ExactlyOne m E) ∧
    (¬ ∀ (m : Model) (E K : m.D → Prop) (Q D M L P : m.D → m.D → Prop),
      EsseBase m E K Q D M L → Sound m E P → Universal m E P →
      (∃ x, Receiver m E x) → ¬ ExactlyOne m E) := by
  constructor
  · intro h
    exact twin_not_unique (h twin twinEsse noPotency emptyParts emptyParts emptyParts emptyParts
      twin.R twin_esse_base twin_sound twin_universal twin_receiver)
  · intro h
    exact h star starEsse noPotency emptyParts emptyParts emptyParts emptyParts
      star.R star_esse_base star_sound star_universal star_receiver star_unique

theorem pure_esse_participation_counterexample :
    EsseBase twin twinEsse noPotency emptyParts emptyParts emptyParts emptyParts ∧
    Sound twin twinEsse twin.R ∧ Universal twin twinEsse twin.R ∧
    Total twin twinEsse twin.R ∧ CommonSource twin twinEsse twin.R ∧
    (∃ x, Receiver twin twinEsse x) ∧ ¬ ExactlyOne twin twinEsse ∧
    ¬ Exclusive twin twin.R ∧ ¬ AllOtherSphere twin twinEsse :=
  ⟨twin_esse_base,twin_sound,twin_universal,common_total twin twinEsse twin.R twin_common,
    twin_common,twin_receiver,twin_not_unique,twin_not_exclusive,twin_not_all_other⟩

end ParticipationAudit
end OIT

#check OIT.ParticipationAudit.exclusive_iff_unique
#check OIT.ParticipationAudit.all_other_implies_unique
#check OIT.ParticipationAudit.unique_and_coverage_all_other
#check OIT.ParticipationAudit.participation_uniqueness_independent
#check OIT.ParticipationAudit.pure_esse_participation_counterexample

#print axioms OIT.ParticipationAudit.universal_common
#print axioms OIT.ParticipationAudit.common_total
#print axioms OIT.ParticipationAudit.shared_exclusive_unique
#print axioms OIT.ParticipationAudit.unique_exclusive
#print axioms OIT.ParticipationAudit.universal_shared
#print axioms OIT.ParticipationAudit.exclusive_iff_unique
#print axioms OIT.ParticipationAudit.all_other_implies_unique
#print axioms OIT.ParticipationAudit.unique_and_coverage_all_other
#print axioms OIT.ParticipationAudit.twin_sound
#print axioms OIT.ParticipationAudit.twin_universal
#print axioms OIT.ParticipationAudit.twin_receiver
#print axioms OIT.ParticipationAudit.twin_common
#print axioms OIT.ParticipationAudit.twin_not_exclusive
#print axioms OIT.ParticipationAudit.twin_not_all_other
#print axioms OIT.ParticipationAudit.star_sound
#print axioms OIT.ParticipationAudit.star_universal
#print axioms OIT.ParticipationAudit.star_receiver
#print axioms OIT.ParticipationAudit.star_common
#print axioms OIT.ParticipationAudit.participation_uniqueness_independent
#print axioms OIT.ParticipationAudit.pure_esse_participation_counterexample

/-! Unum and analogy audit. Motivated by ST I q.11 aa.1,3,4 and
    q.13 a.5. These are explicitly restricted relational reconstructions:
    internal undividedness, perfection comparison and focal participation.
    They are not a full semantics of analogical language, divine essence,
    metaphysical infinity or Aquinas's three historical arguments. -/
namespace OIT
namespace UnumAnalogyAudit
open SimplicityTest ThomisticAudit

-- D and K are proxies for actual internal division and potential division.
-- U is a predicate of individual unity, not a cardinality assertion.
def UnityBase (m : Model) (E U D K : m.D → Prop) : Prop :=
  (∀ x, U x ↔ m.sphere x ∧ ¬ D x) ∧
  (∀ x, m.sphere x ↔ U x) ∧
  (∀ x, E x → U x ∧ ¬ K x)

theorem unity_canonical (m : Model) (E : m.D → Prop)
    (he : ∀ x, E x → m.sphere x) :
    UnityBase m E m.sphere (fun _ => False) (fun x => ¬ E x) := by
  refine ⟨?_,?_,?_⟩
  · intro x
    exact ⟨fun hx => ⟨hx,fun h => h⟩,fun hx => hx.1⟩
  · intro x; exact Iff.rfl
  · intro x hx; exact ⟨he x hx,fun h => h hx⟩

-- C x y means x is no greater than y in the chosen perfection comparison.
def PreorderOn {X : Type} (C : X → X → Prop) : Prop :=
  (∀ x, C x x) ∧ (∀ x y z, C x y → C y z → C x z)

def Greatest (m : Model) (E : m.D → Prop) (C : m.D → m.D → Prop) : Prop :=
  ∀ x y, E x → m.sphere y → C y x

def StrictDominance (m : Model) (E : m.D → Prop) (C : m.D → m.D → Prop) : Prop :=
  ∀ x y, E x → m.sphere y → ¬ E y → C y x ∧ ¬ C x y

def RestrictedAntisym {X : Type} (E : X → Prop) (C : X → X → Prop) : Prop :=
  ∀ x y, E x → E y → C x y → C y x → x = y

theorem greatest_mutual (m : Model) (E : m.D → Prop) (C : m.D → m.D → Prop)
    (he : ∀ x, E x → m.sphere x) (hg : Greatest m E C)
    (x y : m.D) (hx : E x) (hy : E y) : C x y ∧ C y x :=
  ⟨hg y x hy (he x hx),hg x y hx (he y hy)⟩

theorem greatest_antisym_iff_unique (m : Model) (E : m.D → Prop) (C : m.D → m.D → Prop)
    (he : ∀ x, E x → m.sphere x) (hg : Greatest m E C) :
    RestrictedAntisym E C ↔ AtMostOne m E := by
  constructor
  · intro ha x y hx hy
    obtain ⟨hxy,hyx⟩ := greatest_mutual m E C he hg x y hx hy
    exact ha x y hx hy hxy hyx
  · intro hu x y hx hy _ _
    exact hu x y hx hy

def tierCompare {X : Type} (E : X → Prop) (x y : X) : Prop := E x → E y

theorem tier_preorder {X : Type} (E : X → Prop) : PreorderOn (tierCompare E) := by
  exact ⟨fun _ h => h,fun _ _ _ hxy hyz hx => hyz (hxy hx)⟩

theorem tier_greatest (m : Model) (E : m.D → Prop) : Greatest m E (tierCompare E) := by
  intro x y hx _ _
  exact hx

theorem tier_strict (m : Model) (E : m.D → Prop) : StrictDominance m E (tierCompare E) := by
  intro x y hx _ hy
  exact ⟨fun _ => hx,fun h => hy (h hx)⟩

-- Full possession of an admitted family of positive perfections.
def FullPerfection {X F : Type} (E : X → Prop) (H : F → X → Prop) : Prop :=
  ∀ f x, E x → H f x

def PerfectionSeparation {X F : Type} (E : X → Prop) (H : F → X → Prop) : Prop :=
  ∀ x y, E x → E y → x ≠ y →
    ∃ f, (H f x ∧ ¬ H f y) ∨ (H f y ∧ ¬ H f x)

theorem full_separation_iff_unique (m : Model) (E : m.D → Prop) {F : Type}
    (H : F → m.D → Prop) (hf : FullPerfection E H) :
    PerfectionSeparation E H ↔ AtMostOne m E := by
  classical
  constructor
  · intro hs x y hx hy
    by_contra hn
    obtain ⟨f,h⟩ := hs x y hx hy hn
    rcases h with h | h
    · exact h.2 (hf f y hy)
    · exact h.2 (hf f x hx)
  · intro hu x y hx hy hn
    exact (hn (hu x y hx hy)).elim

-- An analogical focal relation: a source is related to itself, a receiver
-- to its participating source(s). This tests focal structure, not meaning.
def FocalSound (m : Model) (E : m.D → Prop) (A : m.D → m.D → Prop) : Prop :=
  ∀ x s, A x s → m.sphere x ∧ E s ∧ (x = s ∨ m.R s x)

def FocalTotal (m : Model) (A : m.D → m.D → Prop) : Prop :=
  ∀ x, m.sphere x → ∃ s, A x s

def FocalSelf (m : Model) (E : m.D → Prop) (A : m.D → m.D → Prop) : Prop :=
  ∀ s, E s → A s s

def FocalHub (m : Model) (A : m.D → m.D → Prop) : Prop :=
  ∃ h, m.sphere h ∧ ∀ x, m.sphere x → ∃ s, A x s ∧ A h s

def GlobalFocus (m : Model) (E : m.D → Prop) (A : m.D → m.D → Prop) : Prop :=
  ∃ s, E s ∧ ∀ x, m.sphere x → A x s

def Focal (m : Model) (E : m.D → Prop) (x s : m.D) : Prop :=
  E s ∧ (x = s ∨ m.R s x)

theorem focal_sound (m : Model) (E : m.D → Prop)
    (hs : Skeleton m) (he : ∀ x, E x → Root m x) : FocalSound m E (Focal m E) := by
  intro x s h
  refine ⟨?_,h.1,h.2⟩
  rcases h.2 with hxs | hr
  · rw [hxs]; exact (he s h.1).1
  · exact (hs.2.2.1 s x hr).2

theorem focal_self (m : Model) (E : m.D → Prop) : FocalSelf m E (Focal m E) :=
  fun s hs => ⟨hs,Or.inl rfl⟩

theorem focal_total (m : Model) (E : m.D → Prop)
    (he : ∀ x, E x ↔ Root m x) (hc : BridgeOmega m) : FocalTotal m (Focal m E) := by
  intro x hx
  obtain ⟨s,hs,hd,hr⟩ := hc x hx
  refine ⟨s,(he s).2 ⟨hs,hd⟩,?_⟩
  rcases hr with h | h
  · exact Or.inl h.symm
  · exact Or.inr h

theorem focal_hub_of_universal (m : Model) (E : m.D → Prop) (A P : m.D → m.D → Prop)
    (ht : FocalTotal m A) (hs : FocalSound m E A)
    (hu : ParticipationAudit.Universal m E P)
    (hb : ∀ s x, P s x → A x s)
    (hr : ∃ x, ParticipationAudit.Receiver m E x) : FocalHub m A := by
  obtain ⟨h,hh⟩ := hr
  refine ⟨h,hh.1,?_⟩
  intro x hx
  obtain ⟨s,hxs⟩ := ht x hx
  exact ⟨s,hxs,hb s h (hu s h (hs x s hxs).2.1 hh)⟩

theorem global_focus_iff_unique (m : Model) (E : m.D → Prop) (A : m.D → m.D → Prop)
    (he : ∀ x, E x → Root m x) (hs : FocalSound m E A)
    (ht : FocalTotal m A) : GlobalFocus m E A ↔ ExactlyOne m E := by
  constructor
  · rintro ⟨s,hsE,hall⟩
    refine ⟨s,hsE,?_⟩
    intro x hx
    rcases (hs x s (hall x (he x hx).1)).2.2 with h | h
    · exact h
    · exact ((he x hx).2 ⟨s,h⟩).elim
  · rintro ⟨s,hsE,hall⟩
    refine ⟨s,hsE,?_⟩
    intro x hx
    obtain ⟨t,htx⟩ := ht x hx
    have hts := hall t (hs x t htx).2.1
    rw [hts] at htx
    exact htx

-- All conditions below are local/relational; GlobalFocus, separation and
-- antisymmetry are intentionally NOT included in the test base.
def AuditBase (m : Model) (E U D K : m.D → Prop) (C A : m.D → m.D → Prop)
    {F : Type} (H : F → m.D → Prop) : Prop :=
  UnityBase m E U D K ∧ PreorderOn C ∧ Greatest m E C ∧ StrictDominance m E C ∧
  FullPerfection E H ∧ FocalSound m E A ∧ FocalTotal m A ∧ FocalSelf m E A ∧ FocalHub m A

def admittedPerfection {X : Type} (E : X → Prop) (_ : Unit) (x : X) : Prop := E x

theorem canonical_audit (m : Model) (E : m.D → Prop)
    (hs : Skeleton m) (he : ∀ x, E x ↔ Root m x) (hc : BridgeOmega m)
    (hu : ParticipationAudit.Universal m E m.R)
    (hr : ∃ x, ParticipationAudit.Receiver m E x) :
    AuditBase m E m.sphere (fun _ => False) (fun x => ¬ E x)
      (tierCompare E) (Focal m E) (admittedPerfection E) := by
  have hroot : ∀ x, E x → Root m x := fun x => (he x).1
  have hsound := focal_sound m E hs hroot
  have htotal := focal_total m E he hc
  refine ⟨unity_canonical m E (fun x hx => (hroot x hx).1),tier_preorder E,
    tier_greatest m E,tier_strict m E,?_,hsound,htotal,focal_self m E,?_⟩
  · intro f x hx; exact hx
  · obtain ⟨h,hh⟩ := hr
    refine ⟨h,hh.1,?_⟩
    intro x hx
    obtain ⟨s,hxs⟩ := htotal x hx
    exact ⟨s,hxs,⟨hxs.1,Or.inr (hu s h hxs.1 hh)⟩⟩

theorem twin_audit : AuditBase twin twinEsse twin.sphere (fun _ => False)
    (fun x => ¬ twinEsse x) (tierCompare twinEsse) (Focal twin twinEsse)
    (admittedPerfection twinEsse) :=
  canonical_audit twin twinEsse twin_basis.1 (fun x => (twin_root x).symm)
    twin_coverage ParticipationAudit.twin_universal ParticipationAudit.twin_receiver

theorem star_audit : AuditBase star starEsse star.sphere (fun _ => False)
    (fun x => ¬ starEsse x) (tierCompare starEsse) (Focal star starEsse)
    (admittedPerfection starEsse) :=
  canonical_audit star starEsse star_basis.1 (fun x => (star_root_unique x).symm)
    (global_implies_coverage star star_global) ParticipationAudit.star_universal ParticipationAudit.star_receiver

theorem twin_not_at_most_one : ¬ AtMostOne twin twinEsse := by
  intro h
  exact (by decide : (0 : Fin 3) ≠ 1)
    (h 0 1 (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2))

theorem twin_no_global_focus : ¬ GlobalFocus twin twinEsse (Focal twin twinEsse) := by
  intro h
  exact twin_not_unique ((global_focus_iff_unique twin twinEsse (Focal twin twinEsse)
    (fun x => (twin_root x).2) (focal_sound twin twinEsse twin_basis.1 (fun x => (twin_root x).2))
    (focal_total twin twinEsse (fun x => (twin_root x).symm) twin_coverage)).1 h)

theorem twin_no_antisym : ¬ RestrictedAntisym twinEsse (tierCompare twinEsse) := by
  intro h
  exact twin_not_at_most_one ((greatest_antisym_iff_unique twin twinEsse (tierCompare twinEsse)
    (fun _ _ => True.intro) (tier_greatest twin twinEsse)).1 h)

theorem twin_no_perfection_separation : ¬ PerfectionSeparation twinEsse (admittedPerfection twinEsse) := by
  intro h
  have hf : FullPerfection twinEsse (admittedPerfection twinEsse) := fun _ _ hx => hx
  exact twin_not_at_most_one ((full_separation_iff_unique twin twinEsse (admittedPerfection twinEsse) hf).1 h)

theorem unity_analogy_independent :
    (¬ ∀ (m : Model) (E K : m.D → Prop) (Q D M L : m.D → m.D → Prop)
      (U V W : m.D → Prop) (C A : m.D → m.D → Prop) (H : Unit → m.D → Prop),
      EsseBase m E K Q D M L → AuditBase m E U V W C A H → ExactlyOne m E) ∧
    (¬ ∀ (m : Model) (E K : m.D → Prop) (Q D M L : m.D → m.D → Prop)
      (U V W : m.D → Prop) (C A : m.D → m.D → Prop) (H : Unit → m.D → Prop),
      EsseBase m E K Q D M L → AuditBase m E U V W C A H → ¬ ExactlyOne m E) := by
  constructor
  · intro h
    exact twin_not_unique (h twin twinEsse noPotency emptyParts emptyParts emptyParts emptyParts
      twin.sphere (fun _ => False) (fun x => ¬ twinEsse x) (tierCompare twinEsse) (Focal twin twinEsse)
      (admittedPerfection twinEsse) twin_esse_base twin_audit)
  · intro h
    exact h star starEsse noPotency emptyParts emptyParts emptyParts emptyParts
      star.sphere (fun _ => False) (fun x => ¬ starEsse x) (tierCompare starEsse) (Focal star starEsse)
      (admittedPerfection starEsse) star_esse_base star_audit star_unique

theorem pure_esse_unum_analogy_counterexample :
    EsseBase twin twinEsse noPotency emptyParts emptyParts emptyParts emptyParts ∧
    ParticipationAudit.Universal twin twinEsse twin.R ∧
    AuditBase twin twinEsse twin.sphere (fun _ => False) (fun x => ¬ twinEsse x)
      (tierCompare twinEsse) (Focal twin twinEsse) (admittedPerfection twinEsse) ∧
    ¬ ExactlyOne twin twinEsse ∧ ¬ GlobalFocus twin twinEsse (Focal twin twinEsse) ∧
    ¬ RestrictedAntisym twinEsse (tierCompare twinEsse) ∧
    ¬ PerfectionSeparation twinEsse (admittedPerfection twinEsse) :=
  ⟨twin_esse_base,ParticipationAudit.twin_universal,twin_audit,twin_not_unique,
    twin_no_global_focus,twin_no_antisym,twin_no_perfection_separation⟩

end UnumAnalogyAudit
end OIT

#check OIT.UnumAnalogyAudit.greatest_antisym_iff_unique
#check OIT.UnumAnalogyAudit.full_separation_iff_unique
#check OIT.UnumAnalogyAudit.global_focus_iff_unique
#check OIT.UnumAnalogyAudit.unity_analogy_independent
#check OIT.UnumAnalogyAudit.pure_esse_unum_analogy_counterexample

#print axioms OIT.UnumAnalogyAudit.unity_canonical
#print axioms OIT.UnumAnalogyAudit.greatest_mutual
#print axioms OIT.UnumAnalogyAudit.greatest_antisym_iff_unique
#print axioms OIT.UnumAnalogyAudit.tier_preorder
#print axioms OIT.UnumAnalogyAudit.tier_greatest
#print axioms OIT.UnumAnalogyAudit.tier_strict
#print axioms OIT.UnumAnalogyAudit.full_separation_iff_unique
#print axioms OIT.UnumAnalogyAudit.focal_sound
#print axioms OIT.UnumAnalogyAudit.focal_self
#print axioms OIT.UnumAnalogyAudit.focal_total
#print axioms OIT.UnumAnalogyAudit.focal_hub_of_universal
#print axioms OIT.UnumAnalogyAudit.global_focus_iff_unique
#print axioms OIT.UnumAnalogyAudit.canonical_audit
#print axioms OIT.UnumAnalogyAudit.twin_audit
#print axioms OIT.UnumAnalogyAudit.star_audit
#print axioms OIT.UnumAnalogyAudit.twin_not_at_most_one
#print axioms OIT.UnumAnalogyAudit.twin_no_global_focus
#print axioms OIT.UnumAnalogyAudit.twin_no_antisym
#print axioms OIT.UnumAnalogyAudit.twin_no_perfection_separation
#print axioms OIT.UnumAnalogyAudit.unity_analogy_independent
#print axioms OIT.UnumAnalogyAudit.pure_esse_unum_analogy_counterexample

/-!
Standalone OIT audit candidate. The object-language signature is two-sorted
first-order with identity. Quantification over models/predicates below is
metatheoretic Lean, not second-order object-language quantification.
The content predicates are abstract proxies, not a theory of modality or
an interpretation of every Thomistic divine attribute.
-/
namespace OIT.DivineAttributesAudit

structure Model where
  D : Type
  C : Type
  E : D → Prop
  good : D → Prop
  eternal : D → Prop
  immutable : D → Prop
  fact : C → Prop
  powerTarget : C → Prop
  willTarget : C → Prop
  knows : D → C → Prop
  can : D → C → Prop
  wills : D → C → Prop

def Attributes (m : Model) (x : m.D) : Prop :=
  m.good x ∧ m.eternal x ∧ m.immutable x ∧
  (∀ p, m.knows x p ↔ m.fact p) ∧
  (∀ p, m.can x p ↔ m.powerTarget p) ∧
  (∀ p, m.wills x p ↔ m.willTarget p)

def Base (m : Model) : Prop :=
  (∃ x, m.E x) ∧ ∀ x, m.E x → Attributes m x

def ExactlyOne (m : Model) : Prop :=
  (∃ x, m.E x) ∧ ∀ x y, m.E x → m.E y → x = y

def SameProfile (m : Model) (x y : m.D) : Prop :=
  (m.good x ↔ m.good y) ∧
  (m.eternal x ↔ m.eternal y) ∧
  (m.immutable x ↔ m.immutable y) ∧
  (∀ p, m.knows x p ↔ m.knows y p) ∧
  (∀ p, m.can x p ↔ m.can y p) ∧
  (∀ p, m.wills x p ↔ m.wills y p)

def AttributeSeparation (m : Model) : Prop :=
  ∀ x y, m.E x → m.E y → SameProfile m x y → x = y

def Indeterminate (target : Model → Prop) : Prop :=
  (∃ m, Base m ∧ target m) ∧ (∃ m, Base m ∧ ¬ target m)

theorem same_profile_of_esse (m : Model) (h : Base m)
    (x y : m.D) (hx : m.E x) (hy : m.E y) : SameProfile m x y := by
  rcases h.2 x hx with ⟨gx, tx, ix, kx, px, wx⟩
  rcases h.2 y hy with ⟨gy, ty, iy, ky, py, wy⟩
  exact ⟨⟨fun _ => gy, fun _ => gx⟩,
    ⟨fun _ => ty, fun _ => tx⟩,
    ⟨fun _ => iy, fun _ => ix⟩,
    fun p => (kx p).trans (ky p).symm,
    fun p => (px p).trans (py p).symm,
    fun p => (wx p).trans (wy p).symm⟩

theorem separation_implies_unique (m : Model) (h : Base m)
    (hs : AttributeSeparation m) : ExactlyOne m := by
  refine ⟨h.1, ?_⟩
  intro x y hx hy
  exact hs x y hx hy (same_profile_of_esse m h x y hx hy)

theorem unique_implies_separation (m : Model) (h : ExactlyOne m) :
    AttributeSeparation m := by
  intro x y hx hy _
  exact h.2 x y hx hy

theorem separation_iff_unique (m : Model) (h : Base m) :
    AttributeSeparation m ↔ ExactlyOne m :=
  ⟨separation_implies_unique m h, unique_implies_separation m⟩

-- Content sort is nontrivial even in the one-object model.
def uniform (D : Type) : Model where
  D := D
  C := Bool
  E := fun _ => True
  good := fun _ => True
  eternal := fun _ => True
  immutable := fun _ => True
  fact := fun p => p = true
  powerTarget := fun p => p = true
  willTarget := fun p => p = false
  knows := fun _ p => p = true
  can := fun _ p => p = true
  wills := fun _ p => p = false

def single : Model := uniform Unit
def twin : Model := uniform Bool

theorem uniform_base (D : Type) (d : D) : Base (uniform D) := by
  refine ⟨⟨d, True.intro⟩, ?_⟩
  intro x hx
  simp [Attributes, uniform]

theorem single_base : Base single := uniform_base Unit ()
theorem twin_base : Base twin := uniform_base Bool false

theorem single_unique : ExactlyOne single := by
  refine ⟨single_base.1, ?_⟩
  intro x y hx hy
  cases x
  cases y
  rfl

theorem twin_not_unique : ¬ ExactlyOne twin := by
  intro h
  have he : (false : Bool) = true := h.2 false true True.intro True.intro
  cases he

theorem twin_not_separation : ¬ AttributeSeparation twin := by
  intro hs
  exact twin_not_unique (separation_implies_unique twin twin_base hs)

theorem uniqueness_independent : Indeterminate ExactlyOne :=
  ⟨⟨single, single_base, single_unique⟩, ⟨twin, twin_base, twin_not_unique⟩⟩

theorem attribute_separation_independent : Indeterminate AttributeSeparation :=
  ⟨⟨single, single_base, unique_implies_separation single single_unique⟩,
   ⟨twin, twin_base, twin_not_separation⟩⟩

theorem twin_identical_attributes_distinct :
    ∃ x y : twin.D, twin.E x ∧ twin.E y ∧ SameProfile twin x y ∧ x ≠ y := by
  refine ⟨false, true, True.intro, True.intro,
    same_profile_of_esse twin twin_base false true True.intro True.intro, ?_⟩
  intro he
  change (false : Bool) = true at he
  cases he

-- Abstract three-way individuation principle. d, a, l are arbitrary
-- binary relations; their particular metaphysical readings are not assumed.
def Excluded (m : Model) (d a l : m.D → m.D → Prop) : Prop :=
  ∀ x y, m.E x → m.E y → ¬ d x y ∧ ¬ a x y ∧ ¬ l x y

def Exhaustive (m : Model) (d a l : m.D → m.D → Prop) : Prop :=
  ∀ x y, m.E x → m.E y → x ≠ y → d x y ∨ a x y ∨ l x y

theorem exhaustiveness_implies_unique (m : Model)
    (d a l : m.D → m.D → Prop) (he : ∃ x, m.E x)
    (hex : Excluded m d a l) (h : Exhaustive m d a l) : ExactlyOne m := by
  classical
  refine ⟨he, ?_⟩
  intro x y hx hy
  by_cases heq : x = y
  · exact heq
  · rcases hex x y hx hy with ⟨hd, ha, hl⟩
    rcases h x y hx hy heq with h1 | h2 | h3
    · exact False.elim (hd h1)
    · exact False.elim (ha h2)
    · exact False.elim (hl h3)

theorem unique_implies_exhaustiveness (m : Model)
    (d a l : m.D → m.D → Prop) (h : ExactlyOne m) : Exhaustive m d a l := by
  intro x y hx hy hne
  exact False.elim (hne (h.2 x y hx hy))

theorem exhaustiveness_iff_unique (m : Model)
    (d a l : m.D → m.D → Prop) (he : ∃ x, m.E x)
    (hex : Excluded m d a l) : Exhaustive m d a l ↔ ExactlyOne m :=
  ⟨exhaustiveness_implies_unique m d a l he hex,
    unique_implies_exhaustiveness m d a l⟩

def emptyRel (m : Model) : m.D → m.D → Prop := fun _ _ => False

theorem empty_excluded (m : Model) :
    Excluded m (emptyRel m) (emptyRel m) (emptyRel m) := by
  intro x y hx hy
  exact ⟨fun h => h, fun h => h, fun h => h⟩

theorem twin_not_exhaustive :
    ¬ Exhaustive twin (emptyRel twin) (emptyRel twin) (emptyRel twin) := by
  intro h
  exact twin_not_unique (exhaustiveness_implies_unique twin _ _ _ twin_base.1
    (empty_excluded twin) h)

theorem exhaustiveness_independent :
    Indeterminate (fun m => Exhaustive m (emptyRel m) (emptyRel m) (emptyRel m)) := by
  exact ⟨⟨single, single_base, unique_implies_exhaustiveness single _ _ _ single_unique⟩,
    ⟨twin, twin_base, twin_not_exhaustive⟩⟩

#print axioms same_profile_of_esse
#print axioms separation_implies_unique
#print axioms unique_implies_separation
#print axioms separation_iff_unique
#print axioms uniform_base
#print axioms single_base
#print axioms twin_base
#print axioms single_unique
#print axioms twin_not_unique
#print axioms twin_not_separation
#print axioms uniqueness_independent
#print axioms attribute_separation_independent
#print axioms twin_identical_attributes_distinct
#print axioms exhaustiveness_implies_unique
#print axioms unique_implies_exhaustiveness
#print axioms exhaustiveness_iff_unique
#print axioms empty_excluded
#print axioms twin_not_exhaustive
#print axioms exhaustiveness_independent
#eval Lean.versionString

end OIT.DivineAttributesAudit

/-!
Standalone OIT audit. Two-sorted first-order signature with equality;
model quantification in Lean is metatheoretic. Unlimited and perfect are
abstract predicates, not cardinal infinity, modality or a complete
Thomistic analysis. Capacity soundness is a stipulated necessary condition
on limitation, not a claim that missing capacity proves causal limitation.
-/
namespace OIT.MutualLimitationAudit

structure Model where
  D : Type
  C : Type
  E : D → Prop
  unlimited : D → Prop
  perfect : D → Prop
  admissible : C → Prop
  can : D → C → Prop
  limits : D → D → Prop

def NoIncoming (m : Model) : Prop :=
  ∀ x y, m.unlimited y → ¬ m.limits x y

def Core (m : Model) : Prop :=
  (∃ x, m.E x) ∧ (∀ x, m.E x → m.unlimited x ∧ m.perfect x) ∧ NoIncoming m

def FullCapacity (m : Model) : Prop :=
  ∀ x p, m.unlimited x → m.admissible p → m.can x p

def SoundLimitation (m : Model) : Prop :=
  ∀ x y, m.limits x y → ∃ p, m.admissible p ∧ ¬ m.can y p

def CapacityBase (m : Model) : Prop :=
  (∃ x, m.E x) ∧ (∀ x, m.E x → m.unlimited x ∧ m.perfect x) ∧
  FullCapacity m ∧ SoundLimitation m

def ExactlyOne (m : Model) : Prop :=
  (∃ x, m.E x) ∧ ∀ x y, m.E x → m.E y → x = y

def LimitationBridge (m : Model) : Prop :=
  ∀ x y, m.E x → m.E y → x ≠ y → m.limits x y ∨ m.limits y x

def MutualBridge (m : Model) : Prop :=
  ∀ x y, m.E x → m.E y → x ≠ y → m.limits x y ∧ m.limits y x

def Nontrivial (m : Model) : Prop := ∃ x y, m.limits x y

def RichBase (m : Model) : Prop := CapacityBase m ∧ Nontrivial m

def Indeterminate (base target : Model → Prop) : Prop :=
  (∃ m, base m ∧ target m) ∧ (∃ m, base m ∧ ¬ target m)

theorem capacity_excludes_incoming (m : Model) (hc : FullCapacity m)
    (hs : SoundLimitation m) : NoIncoming m := by
  intro x y hy hl
  rcases hs x y hl with ⟨p, hp, hn⟩
  exact hn (hc y p hy hp)

theorem capacity_base_implies_core (m : Model) (h : CapacityBase m) : Core m :=
  ⟨h.1, h.2.1, capacity_excludes_incoming m h.2.2.1 h.2.2.2⟩

theorem esse_pair_no_limitation (m : Model) (h : Core m)
    (x y : m.D) (hx : m.E x) (hy : m.E y) :
    ¬ m.limits x y ∧ ¬ m.limits y x :=
  ⟨h.2.2 x y (h.2.1 y hy).1, h.2.2 y x (h.2.1 x hx).1⟩

theorem bridge_implies_unique (m : Model) (h : Core m)
    (hb : LimitationBridge m) : ExactlyOne m := by
  classical
  refine ⟨h.1, ?_⟩
  intro x y hx hy
  by_cases he : x = y
  · exact he
  · rcases esse_pair_no_limitation m h x y hx hy with ⟨hn1, hn2⟩
    rcases hb x y hx hy he with hl | hl
    · exact False.elim (hn1 hl)
    · exact False.elim (hn2 hl)

theorem unique_implies_bridge (m : Model) (h : ExactlyOne m) : LimitationBridge m := by
  intro x y hx hy hn
  exact False.elim (hn (h.2 x y hx hy))

theorem bridge_iff_unique (m : Model) (h : Core m) :
    LimitationBridge m ↔ ExactlyOne m :=
  ⟨bridge_implies_unique m h, unique_implies_bridge m⟩

theorem mutual_implies_bridge (m : Model) (h : MutualBridge m) : LimitationBridge m := by
  intro x y hx hy hn
  exact Or.inl (h x y hx hy hn).1

theorem unique_implies_mutual (m : Model) (h : ExactlyOne m) : MutualBridge m := by
  intro x y hx hy hn
  exact False.elim (hn (h.2 x y hx hy))

theorem mutual_iff_unique (m : Model) (h : Core m) : MutualBridge m ↔ ExactlyOne m :=
  ⟨fun hm => bridge_implies_unique m h (mutual_implies_bridge m hm), unique_implies_mutual m⟩

-- An extra limited object (none) in BOTH models. Every some d is unlimited.
-- Both content targets are admissible, but none lacks the true target.
def family (D : Type) : Model where
  D := Option D
  C := Bool
  E := fun x => ∃ d, x = some d
  unlimited := fun x => ∃ d, x = some d
  perfect := fun x => ∃ d, x = some d
  admissible := fun _ => True
  can := fun x p => (∃ d, x = some d) ∨ p = false
  limits := fun x y => (∃ d, x = some d) ∧ y = none

def single : Model := family Unit
def twin : Model := family Bool

theorem family_capacity_base (D : Type) (d : D) : CapacityBase (family D) := by
  refine ⟨⟨some d, ⟨d, rfl⟩⟩, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨hx, hx⟩
  · intro x p hx hp
    exact Or.inl hx
  · intro x y hl
    change (∃ d : D, x = some d) ∧ y = none at hl
    have hy := hl.2
    subst y
    refine ⟨true, True.intro, ?_⟩
    intro hc
    change (∃ d : D, (none : Option D) = some d) ∨ (true : Bool) = false at hc
    rcases hc with ⟨z, hz⟩ | hf
    · cases hz
    · cases hf

theorem family_nontrivial (D : Type) (d : D) : Nontrivial (family D) := by
  exact ⟨some d, none, ⟨⟨d, rfl⟩, rfl⟩⟩

theorem single_rich : RichBase single :=
  ⟨family_capacity_base Unit (), family_nontrivial Unit ()⟩

theorem twin_rich : RichBase twin :=
  ⟨family_capacity_base Bool false, family_nontrivial Bool false⟩

theorem single_unique : ExactlyOne single := by
  refine ⟨single_rich.1.1, ?_⟩
  intro x y hx hy
  change ∃ d : Unit, x = some d at hx
  change ∃ d : Unit, y = some d at hy
  rcases hx with ⟨a, ha⟩
  rcases hy with ⟨b, hb⟩
  cases a
  cases b
  exact ha.trans hb.symm

theorem twin_not_unique : ¬ ExactlyOne twin := by
  intro h
  have he : (some false : Option Bool) = some true :=
    h.2 (some false) (some true) ⟨false, rfl⟩ ⟨true, rfl⟩
  have hb : (false : Bool) = true := Option.some.inj he
  cases hb

theorem twin_nonvacuous_counterexample :
    ∃ a b c : twin.D, twin.E a ∧ twin.E b ∧ ¬ twin.E c ∧ a ≠ b ∧
      ¬ twin.limits a b ∧ ¬ twin.limits b a ∧ twin.limits a c ∧ twin.limits b c := by
  have ha : twin.E (some false) := ⟨false, rfl⟩
  have hb : twin.E (some true) := ⟨true, rfl⟩
  have hcore := capacity_base_implies_core twin twin_rich.1
  have hn := esse_pair_no_limitation twin hcore (some false) (some true) ha hb
  refine ⟨some false, some true, none, ha, hb, ?_, ?_, hn.1, hn.2, ?_, ?_⟩
  · intro hc
    change ∃ d : Bool, (none : Option Bool) = some d at hc
    rcases hc with ⟨d, hd⟩
    cases hd
  · intro he
    change (some false : Option Bool) = some true at he
    have h : (false : Bool) = true := Option.some.inj he
    cases h
  · exact ⟨⟨false, rfl⟩, rfl⟩
  · exact ⟨⟨true, rfl⟩, rfl⟩

theorem uniqueness_independent : Indeterminate RichBase ExactlyOne :=
  ⟨⟨single, single_rich, single_unique⟩, ⟨twin, twin_rich, twin_not_unique⟩⟩

theorem bridge_independent : Indeterminate RichBase LimitationBridge := by
  refine ⟨⟨single, single_rich, unique_implies_bridge single single_unique⟩,
    ⟨twin, twin_rich, ?_⟩⟩
  intro hb
  exact twin_not_unique (bridge_implies_unique twin
    (capacity_base_implies_core twin twin_rich.1) hb)

theorem mutual_independent : Indeterminate RichBase MutualBridge := by
  refine ⟨⟨single, single_rich, unique_implies_mutual single single_unique⟩,
    ⟨twin, twin_rich, ?_⟩⟩
  intro hb
  exact twin_not_unique ((mutual_iff_unique twin
    (capacity_base_implies_core twin twin_rich.1)).mp hb)

#print axioms capacity_excludes_incoming
#print axioms capacity_base_implies_core
#print axioms esse_pair_no_limitation
#print axioms bridge_implies_unique
#print axioms unique_implies_bridge
#print axioms bridge_iff_unique
#print axioms mutual_implies_bridge
#print axioms unique_implies_mutual
#print axioms mutual_iff_unique
#print axioms family_capacity_base
#print axioms family_nontrivial
#print axioms single_rich
#print axioms twin_rich
#print axioms single_unique
#print axioms twin_not_unique
#print axioms twin_nonvacuous_counterexample
#print axioms uniqueness_independent
#print axioms bridge_independent
#print axioms mutual_independent
#eval Lean.versionString

end OIT.MutualLimitationAudit

/-!
Standalone semantic OIT audit. Two-sorted FOL signature with equality;
quantification over Model is metatheoretic. Perfections are first-order
objects, not quantified predicates. Grounding is an abstract relation.
The audit does not assert that this signature exhausts Thomistic plenitude.
-/
namespace OIT.PlenitudeAudit

structure Model where
  D : Type
  P : Type
  E : D → Prop
  good : P → Prop
  has : D → P → Prop
  grounds : D → D → Prop

def ExactlyOne (m : Model) : Prop :=
  (∃ x, m.E x) ∧ ∀ x y, m.E x → m.E y → x = y

def Full (m : Model) : Prop :=
  ∀ x p, m.E x → m.good p → m.has x p

def Coverage (m : Model) : Prop :=
  ∀ x y, m.E x → ¬ m.E y → m.grounds x y

def Root (m : Model) : Prop :=
  ∀ x y, m.E y → ¬ m.grounds x y

def StrictGround (m : Model) : Prop :=
  (∀ x, ¬ m.grounds x x) ∧
  (∀ x y z, m.grounds x y → m.grounds y z → m.grounds x z)

def ImperfectDerived (m : Model) : Prop :=
  ∃ y p, ¬ m.E y ∧ m.good p ∧ ¬ m.has y p

def Base (m : Model) : Prop :=
  (∃ x, m.E x) ∧ Full m ∧ Coverage m ∧ Root m ∧ StrictGround m ∧ ImperfectDerived m

-- Stronger than coverage: each E grounds EVERY numerically distinct object.
def TotalOther (m : Model) : Prop :=
  ∀ x y, m.E x → x ≠ y → m.grounds x y

-- Exclusivity of a perfection that exists and is shared by every E.
def ExclusivePerfection (m : Model) : Prop :=
  ∃ p, m.good p ∧ ∀ x y, m.E x → m.E y → m.has x p → m.has y p → x = y

-- No two E may ground the same dependent (not global unique causation).
def ExclusiveGround (m : Model) : Prop :=
  ∀ x y z, m.E x → m.E y → m.grounds x z → m.grounds y z → x = y

def Indeterminate (base target : Model → Prop) : Prop :=
  (∃ m, base m ∧ target m) ∧ (∃ m, base m ∧ ¬ target m)

theorem same_good_profile (m : Model) (h : Base m)
    (x y : m.D) (hx : m.E x) (hy : m.E y) (p : m.P) (hp : m.good p) :
    m.has x p ↔ m.has y p :=
  ⟨fun _ => h.2.1 y p hy hp, fun _ => h.2.1 x p hx hp⟩

theorem common_dependent (m : Model) (h : Base m)
    (x y : m.D) (hx : m.E x) (hy : m.E y) :
    ∃ z, ¬ m.E z ∧ m.grounds x z ∧ m.grounds y z := by
  rcases h.2.2.2.2.2 with ⟨z, p, hz, hp, hn⟩
  exact ⟨z, hz, h.2.2.1 x z hx hz, h.2.2.1 y z hy hz⟩

theorem total_other_implies_unique (m : Model) (h : Base m)
    (ht : TotalOther m) : ExactlyOne m := by
  classical
  refine ⟨h.1, ?_⟩
  intro x y hx hy
  by_cases he : x = y
  · exact he
  · exact False.elim (h.2.2.2.1 x y hy (ht x y hx he))

theorem unique_implies_total_other (m : Model) (h : Base m)
    (hu : ExactlyOne m) : TotalOther m := by
  intro x y hx hn
  apply h.2.2.1 x y hx
  intro hy
  exact hn (hu.2 x y hx hy)

theorem total_other_iff_unique (m : Model) (h : Base m) :
    TotalOther m ↔ ExactlyOne m :=
  ⟨total_other_implies_unique m h, unique_implies_total_other m h⟩

-- Even without the Root axiom, strict grounding rules out two distinct E
-- if each E grounds every other object.
theorem total_other_strict_implies_unique (m : Model) (hex : ∃ x, m.E x)
    (hs : StrictGround m) (ht : TotalOther m) : ExactlyOne m := by
  classical
  refine ⟨hex, ?_⟩
  intro x y hx hy
  by_cases he : x = y
  · exact he
  · have hyx : y ≠ x := fun h => he h.symm
    exact False.elim (hs.1 x (hs.2 x y x (ht x y hx he) (ht y x hy hyx)))

theorem exclusive_perfection_implies_unique (m : Model) (h : Base m)
    (hp : ExclusivePerfection m) : ExactlyOne m := by
  rcases hp with ⟨p, hg, he⟩
  exact ⟨h.1, fun x y hx hy => he x y hx hy (h.2.1 x p hx hg) (h.2.1 y p hy hg)⟩

theorem unique_implies_exclusive_perfection (m : Model) (h : Base m)
    (hu : ExactlyOne m) : ExclusivePerfection m := by
  rcases h.2.2.2.2.2 with ⟨z, p, hz, hp, hn⟩
  exact ⟨p, hp, fun x y hx hy _ _ => hu.2 x y hx hy⟩

theorem exclusive_perfection_iff_unique (m : Model) (h : Base m) :
    ExclusivePerfection m ↔ ExactlyOne m :=
  ⟨exclusive_perfection_implies_unique m h, unique_implies_exclusive_perfection m h⟩

theorem exclusive_ground_implies_unique (m : Model) (h : Base m)
    (hg : ExclusiveGround m) : ExactlyOne m := by
  refine ⟨h.1, ?_⟩
  intro x y hx hy
  rcases common_dependent m h x y hx hy with ⟨z, hz, hxz, hyz⟩
  exact hg x y z hx hy hxz hyz

theorem unique_implies_exclusive_ground (m : Model) (hu : ExactlyOne m) :
    ExclusiveGround m := by
  intro x y z hx hy hxz hyz
  exact hu.2 x y hx hy

theorem exclusive_ground_iff_unique (m : Model) (h : Base m) :
    ExclusiveGround m ↔ ExactlyOne m :=
  ⟨exclusive_ground_implies_unique m h, unique_implies_exclusive_ground m⟩

-- Roots are some d; the derived object is none. Both Bool perfections
-- are good, and the derived object has only false. All roots ground none.
def family (D : Type) : Model where
  D := Option D
  P := Bool
  E := fun x => ∃ d, x = some d
  good := fun _ => True
  has := fun x p => (∃ d, x = some d) ∨ p = false
  grounds := fun x y => (∃ d, x = some d) ∧ y = none

def single : Model := family Unit
def twin : Model := family Bool

theorem family_base (D : Type) (d : D) : Base (family D) := by
  refine ⟨⟨some d, ⟨d, rfl⟩⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x p hx hp
    exact Or.inl hx
  · intro x y hx hy
    refine ⟨hx, ?_⟩
    change ¬ (∃ a : D, y = some a) at hy
    cases y with
    | none => rfl
    | some a => exact False.elim (hy ⟨a, rfl⟩)
  · intro x y hy hg
    change (∃ a : D, y = some a) at hy
    change (∃ a : D, x = some a) ∧ y = none at hg
    rcases hy with ⟨a, ha⟩
    have he : (none : Option D) = some a := hg.2.symm.trans ha
    cases he
  · constructor
    · intro x hg
      change (∃ a : D, x = some a) ∧ x = none at hg
      rcases hg.1 with ⟨a, ha⟩
      have he : (none : Option D) = some a := hg.2.symm.trans ha
      cases he
    · intro x y z hxy hyz
      change (∃ a : D, x = some a) ∧ y = none at hxy
      change (∃ a : D, y = some a) ∧ z = none at hyz
      exact ⟨hxy.1, hyz.2⟩
  · refine ⟨none, true, ?_, True.intro, ?_⟩
    · intro he
      change ∃ a : D, (none : Option D) = some a at he
      rcases he with ⟨a, ha⟩
      cases ha
    · intro hp
      change (∃ a : D, (none : Option D) = some a) ∨ (true : Bool) = false at hp
      rcases hp with ⟨a, ha⟩ | hf
      · cases ha
      · cases hf

theorem single_base : Base single := family_base Unit ()
theorem twin_base : Base twin := family_base Bool false

theorem single_unique : ExactlyOne single := by
  refine ⟨single_base.1, ?_⟩
  intro x y hx hy
  change ∃ a : Unit, x = some a at hx
  change ∃ b : Unit, y = some b at hy
  rcases hx with ⟨a, ha⟩
  rcases hy with ⟨b, hb⟩
  cases a
  cases b
  exact ha.trans hb.symm

theorem twin_distinct : (some false : twin.D) ≠ some true := by
  intro he
  change (some false : Option Bool) = some true at he
  have hf : (false : Bool) = true := Option.some.inj he
  cases hf

theorem twin_not_unique : ¬ ExactlyOne twin := by
  intro hu
  exact twin_distinct (hu.2 (some false) (some true) ⟨false, rfl⟩ ⟨true, rfl⟩)

theorem twin_full_common_dependent :
    ∃ a b c : twin.D, twin.E a ∧ twin.E b ∧ a ≠ b ∧ ¬ twin.E c ∧
      (∀ p, twin.good p → twin.has a p ∧ twin.has b p) ∧
      twin.grounds a c ∧ twin.grounds b c ∧
      ¬ twin.grounds a b ∧ ¬ twin.grounds b a := by
  have ha : twin.E (some false) := ⟨false, rfl⟩
  have hb : twin.E (some true) := ⟨true, rfl⟩
  rcases common_dependent twin twin_base (some false) (some true) ha hb with ⟨c, hc, hac, hbc⟩
  exact ⟨some false, some true, c, ha, hb, twin_distinct, hc,
    fun p hp => ⟨twin_base.2.1 _ p ha hp, twin_base.2.1 _ p hb hp⟩,
    hac, hbc, twin_base.2.2.2.1 _ _ hb, twin_base.2.2.2.1 _ _ ha⟩

theorem uniqueness_independent : Indeterminate Base ExactlyOne :=
  ⟨⟨single, single_base, single_unique⟩, ⟨twin, twin_base, twin_not_unique⟩⟩

theorem total_other_independent : Indeterminate Base TotalOther := by
  refine ⟨⟨single, single_base, unique_implies_total_other single single_base single_unique⟩,
    ⟨twin, twin_base, ?_⟩⟩
  intro ht
  exact twin_not_unique (total_other_implies_unique twin twin_base ht)

theorem exclusive_perfection_independent : Indeterminate Base ExclusivePerfection := by
  refine ⟨⟨single, single_base, unique_implies_exclusive_perfection single single_base single_unique⟩,
    ⟨twin, twin_base, ?_⟩⟩
  intro hp
  exact twin_not_unique (exclusive_perfection_implies_unique twin twin_base hp)

theorem exclusive_ground_independent : Indeterminate Base ExclusiveGround := by
  refine ⟨⟨single, single_base, unique_implies_exclusive_ground single single_unique⟩,
    ⟨twin, twin_base, ?_⟩⟩
  intro hg
  exact twin_not_unique (exclusive_ground_implies_unique twin twin_base hg)

#print axioms same_good_profile
#print axioms common_dependent
#print axioms total_other_implies_unique
#print axioms unique_implies_total_other
#print axioms total_other_iff_unique
#print axioms total_other_strict_implies_unique
#print axioms exclusive_perfection_implies_unique
#print axioms unique_implies_exclusive_perfection
#print axioms exclusive_perfection_iff_unique
#print axioms exclusive_ground_implies_unique
#print axioms unique_implies_exclusive_ground
#print axioms exclusive_ground_iff_unique
#print axioms family_base
#print axioms single_base
#print axioms twin_base
#print axioms single_unique
#print axioms twin_distinct
#print axioms twin_not_unique
#print axioms twin_full_common_dependent
#print axioms uniqueness_independent
#print axioms total_other_independent
#print axioms exclusive_perfection_independent
#print axioms exclusive_ground_independent
#eval Lean.versionString

end OIT.PlenitudeAudit

/-!
Standalone semantic OIT audit, two-sorted first-order signature with equality.
D = agents, P = issues; Bool indexes the two opposite outcomes of an issue.
Ability is a primitive relational predicate, NOT a modal operator. Actual
realization is evaluated in a single model. No claim is made that this
abstract account exhausts metaphysical omnipotence or agency.
Quantification over models occurs only at the metatheoretic level.
- AA: agreement and effective will; no independent-choice axiom assumed.
-/
namespace OIT.CausalCompetitionAudit

structure Model where
  D : Type
  P : Type
  E : D → Prop
  can : D → P → Bool → Prop
  wills : D → P → Bool → Prop
  realizes : D → P → Bool → Prop
  actual : P → Bool → Prop

def ExactlyOne (m : Model) : Prop :=
  (∃ x, m.E x) ∧ ∀ x y, m.E x → m.E y → x = y

def Omnipotent (m : Model) : Prop :=
  ∀ x p b, m.E x → m.can x p b

def EffectiveWill (m : Model) : Prop :=
  ∀ x p b, m.E x → m.wills x p b → m.realizes x p b

def SoundRealization (m : Model) : Prop :=
  ∀ x p b, m.realizes x p b → m.actual p b

def CoherentActual (m : Model) : Prop :=
  ∀ p, m.actual p true → ¬ m.actual p false

def Active (m : Model) : Prop :=
  ∃ x p, m.E x ∧ m.wills x p true

structure Base (m : Model) : Prop where
  existsE : ∃ x, m.E x
  issues : ∃ p : m.P, True
  ability : Omnipotent m
  effective : EffectiveWill m
  sound : SoundRealization m
  coherent : CoherentActual m
  active : Active m

def PossibleOpposition (m : Model) (x y : m.D) : Prop :=
  ∃ p, m.can x p true ∧ m.can y p false

def OppositeWill (m : Model) (x y : m.D) : Prop :=
  ∃ p, m.wills x p true ∧ m.wills y p false

def ActualConflict (m : Model) (x y : m.D) : Prop :=
  ∃ p, m.realizes x p true ∧ m.realizes y p false

def WillBridge (m : Model) : Prop :=
  ∀ x y, m.E x → m.E y → x ≠ y → OppositeWill m x y ∨ OppositeWill m y x

def ConflictBridge (m : Model) : Prop :=
  ∀ x y, m.E x → m.E y → x ≠ y → ActualConflict m x y ∨ ActualConflict m y x

def ExclusivePower (m : Model) : Prop :=
  ∀ x y p b, m.E x → m.E y → m.can x p b → m.can y p b → x = y

-- Every ability is exercised in this very same actual situation.
-- This is not the mere possession of a power.
def UnconditionalExercise (m : Model) : Prop :=
  ∀ x p b, m.E x → m.can x p b → m.realizes x p b

def Indeterminate (base target : Model → Prop) : Prop :=
  (∃ m, base m ∧ target m) ∧ (∃ m, base m ∧ ¬ target m)

theorem possible_opposition (m : Model) (h : Base m)
    (x y : m.D) (hx : m.E x) (hy : m.E y) : PossibleOpposition m x y := by
  rcases h.issues with ⟨p, _⟩
  exact ⟨p, h.ability x p true hx, h.ability y p false hy⟩

theorem no_actual_conflict (m : Model) (h : Base m) (x y : m.D) :
    ¬ ActualConflict m x y := by
  rintro ⟨p, hx, hy⟩
  exact h.coherent p (h.sound x p true hx) (h.sound y p false hy)

theorem opposite_will_implies_conflict (m : Model) (h : Base m)
    (x y : m.D) (hx : m.E x) (hy : m.E y) (hw : OppositeWill m x y) :
    ActualConflict m x y := by
  rcases hw with ⟨p, hxp, hyp⟩
  exact ⟨p, h.effective x p true hx hxp, h.effective y p false hy hyp⟩

theorem no_opposite_will (m : Model) (h : Base m)
    (x y : m.D) (hx : m.E x) (hy : m.E y) : ¬ OppositeWill m x y := by
  intro hw
  exact no_actual_conflict m h x y (opposite_will_implies_conflict m h x y hx hy hw)

theorem will_bridge_implies_unique (m : Model) (h : Base m)
    (hb : WillBridge m) : ExactlyOne m := by
  classical
  refine ⟨h.existsE, ?_⟩
  intro x y hx hy
  by_cases he : x = y
  · exact he
  · rcases hb x y hx hy he with hw | hw
    · exact False.elim (no_opposite_will m h x y hx hy hw)
    · exact False.elim (no_opposite_will m h y x hy hx hw)

theorem unique_implies_will_bridge (m : Model) (hu : ExactlyOne m) : WillBridge m := by
  intro x y hx hy hn
  exact False.elim (hn (hu.2 x y hx hy))

theorem will_bridge_iff_unique (m : Model) (h : Base m) :
    WillBridge m ↔ ExactlyOne m :=
  ⟨will_bridge_implies_unique m h, unique_implies_will_bridge m⟩

theorem will_bridge_implies_conflict_bridge (m : Model) (h : Base m)
    (hb : WillBridge m) : ConflictBridge m := by
  intro x y hx hy hn
  rcases hb x y hx hy hn with hw | hw
  · exact Or.inl (opposite_will_implies_conflict m h x y hx hy hw)
  · exact Or.inr (opposite_will_implies_conflict m h y x hy hx hw)

theorem conflict_bridge_implies_unique (m : Model) (h : Base m)
    (hb : ConflictBridge m) : ExactlyOne m := by
  classical
  refine ⟨h.existsE, ?_⟩
  intro x y hx hy
  by_cases he : x = y
  · exact he
  · rcases hb x y hx hy he with hc | hc
    · exact False.elim (no_actual_conflict m h x y hc)
    · exact False.elim (no_actual_conflict m h y x hc)

theorem unique_implies_conflict_bridge (m : Model) (hu : ExactlyOne m) : ConflictBridge m := by
  intro x y hx hy hn
  exact False.elim (hn (hu.2 x y hx hy))

theorem conflict_bridge_iff_unique (m : Model) (h : Base m) :
    ConflictBridge m ↔ ExactlyOne m :=
  ⟨conflict_bridge_implies_unique m h, unique_implies_conflict_bridge m⟩

theorem exclusive_power_implies_unique (m : Model) (h : Base m)
    (hb : ExclusivePower m) : ExactlyOne m := by
  refine ⟨h.existsE, ?_⟩
  intro x y hx hy
  rcases h.issues with ⟨p, _⟩
  exact hb x y p true hx hy (h.ability x p true hx) (h.ability y p true hy)

theorem unique_implies_exclusive_power (m : Model) (hu : ExactlyOne m) : ExclusivePower m := by
  intro x y p b hx hy _ _
  exact hu.2 x y hx hy

theorem exclusive_power_iff_unique (m : Model) (h : Base m) :
    ExclusivePower m ↔ ExactlyOne m :=
  ⟨exclusive_power_implies_unique m h, unique_implies_exclusive_power m⟩

-- Even one E suffices for a contradiction if every possible action
-- must actually occur simultaneously in the same situation.
theorem unconditional_exercise_impossible (m : Model) (h : Base m) :
    ¬ UnconditionalExercise m := by
  intro he
  rcases h.existsE with ⟨x, hx⟩
  rcases possible_opposition m h x x hx hx with ⟨p, ht, hf⟩
  exact no_actual_conflict m h x x ⟨p, he x p true hx ht, he x p false hx hf⟩

-- Nonempty families of agents, one issue, both outcomes within every
-- agent's power, and the true outcome willed and realized by each agent.
def family (D : Type) : Model where
  D := D
  P := Unit
  E := fun _ => True
  can := fun _ _ _ => True
  wills := fun _ _ b => b = true
  realizes := fun _ _ b => b = true
  actual := fun _ b => b = true

def single : Model := family Unit
def twin : Model := family Bool

theorem family_base (D : Type) (d : D) : Base (family D) := by
  constructor
  · exact ⟨d, True.intro⟩
  · exact ⟨(), True.intro⟩
  · intro x p b hx
    exact True.intro
  · intro x p b hx hw
    exact hw
  · intro x p b hr
    exact hr
  · intro p ht hf
    change (false : Bool) = true at hf
    cases hf
  · exact ⟨d, (), True.intro, rfl⟩

theorem single_base : Base single := family_base Unit ()
theorem twin_base : Base twin := family_base Bool false

theorem single_unique : ExactlyOne single := by
  refine ⟨single_base.existsE, ?_⟩
  intro x y hx hy
  change Unit at x
  change Unit at y
  cases x
  cases y
  rfl

theorem twin_distinct : (false : twin.D) ≠ true := by
  intro he
  change (false : Bool) = true at he
  cases he

theorem twin_not_unique : ¬ ExactlyOne twin := by
  intro hu
  exact twin_distinct (hu.2 false true True.intro True.intro)

theorem twin_agreement_nonvacuous :
    ∃ x y : twin.D, twin.E x ∧ twin.E y ∧ x ≠ y ∧
      PossibleOpposition twin x y ∧
      (∀ p b, twin.wills x p b ↔ twin.wills y p b) ∧
      (∃ p, twin.wills x p true ∧ twin.wills y p true ∧
        twin.realizes x p true ∧ twin.realizes y p true) ∧
      ¬ OppositeWill twin x y ∧ ¬ ActualConflict twin x y := by
  refine ⟨false, true, True.intro, True.intro, twin_distinct,
    possible_opposition twin twin_base false true True.intro True.intro,
    ?_, ?_, no_opposite_will twin twin_base false true True.intro True.intro,
    no_actual_conflict twin twin_base false true⟩
  · intro p b
    exact Iff.rfl
  · exact ⟨(), rfl, rfl, rfl, rfl⟩

theorem uniqueness_independent : Indeterminate Base ExactlyOne :=
  ⟨⟨single, single_base, single_unique⟩, ⟨twin, twin_base, twin_not_unique⟩⟩

theorem will_bridge_independent : Indeterminate Base WillBridge := by
  refine ⟨⟨single, single_base, unique_implies_will_bridge single single_unique⟩,
    ⟨twin, twin_base, ?_⟩⟩
  intro hb
  exact twin_not_unique (will_bridge_implies_unique twin twin_base hb)

theorem conflict_bridge_independent : Indeterminate Base ConflictBridge := by
  refine ⟨⟨single, single_base, unique_implies_conflict_bridge single single_unique⟩,
    ⟨twin, twin_base, ?_⟩⟩
  intro hb
  exact twin_not_unique (conflict_bridge_implies_unique twin twin_base hb)

theorem exclusive_power_independent : Indeterminate Base ExclusivePower := by
  refine ⟨⟨single, single_base, unique_implies_exclusive_power single single_unique⟩,
    ⟨twin, twin_base, ?_⟩⟩
  intro hb
  exact twin_not_unique (exclusive_power_implies_unique twin twin_base hb)

#print axioms possible_opposition
#print axioms no_actual_conflict
#print axioms opposite_will_implies_conflict
#print axioms no_opposite_will
#print axioms will_bridge_implies_unique
#print axioms unique_implies_will_bridge
#print axioms will_bridge_iff_unique
#print axioms will_bridge_implies_conflict_bridge
#print axioms conflict_bridge_implies_unique
#print axioms unique_implies_conflict_bridge
#print axioms conflict_bridge_iff_unique
#print axioms exclusive_power_implies_unique
#print axioms unique_implies_exclusive_power
#print axioms exclusive_power_iff_unique
#print axioms unconditional_exercise_impossible
#print axioms family_base
#print axioms single_base
#print axioms twin_base
#print axioms single_unique
#print axioms twin_distinct
#print axioms twin_not_unique
#print axioms twin_agreement_nonvacuous
#print axioms uniqueness_independent
#print axioms will_bridge_independent
#print axioms conflict_bridge_independent
#print axioms exclusive_power_independent
#eval Lean.versionString

end OIT.CausalCompetitionAudit

/-!
Standalone semantic audit. Two first-order sorts (agents and scenarios),
with equality, Boolean-valued choice and outcome functions, and E.
Scenarios are ordinary objects, not modal worlds with an accessibility
semantics. Quantification over models is metatheoretic. A single outcome
per scenario is part of the signature. Opportunity is existential over
scenarios; sovereignty is universal. These are explicit abstractions,
not definitions of metaphysical omnipotence or counterfactual causation.
-/
namespace OIT.IndependentAgencyAudit

structure Model where
  D : Type
  S : Type
  E : D → Prop
  will : D → S → Bool
  outcome : S → Bool

def ExactlyOne (m : Model) : Prop :=
  (∃ x, m.E x) ∧ ∀ x y, m.E x → m.E y → x = y

def IndividualOpportunity (m : Model) : Prop :=
  ∀ x, m.E x → ∀ b : Bool, ∃ s, m.will x s = b ∧ m.outcome s = b

structure Base (m : Model) : Prop where
  existsE : ∃ x, m.E x
  opportunity : IndividualOpportunity m

-- Ordered pairs: swapping x and y tests the other agent's opportunity.
def PairOpportunity (m : Model) : Prop :=
  ∀ x y, m.E x → m.E y → x ≠ y → ∀ b c : Bool,
    ∃ s, m.will x s = b ∧ m.will y s = c ∧ m.outcome s = b

def PairChoice (m : Model) : Prop :=
  ∀ x y, m.E x → m.E y → x ≠ y → ∀ b c : Bool,
    ∃ s, m.will x s = b ∧ m.will y s = c

def OppositionBridge (m : Model) : Prop :=
  ∀ x y, m.E x → m.E y → x ≠ y →
    ∃ s, m.will x s = true ∧ m.will y s = false

def Sovereign (m : Model) (x : m.D) : Prop :=
  ∀ s, m.will x s = m.outcome s

def UniversalSovereignty (m : Model) : Prop :=
  ∀ x, m.E x → Sovereign m x

def PairSovereignty (m : Model) : Prop :=
  ∀ x y, m.E x → m.E y → x ≠ y → Sovereign m x ∧ Sovereign m y

def Indeterminate (base target : Model → Prop) : Prop :=
  (∃ m, base m ∧ target m) ∧ (∃ m, base m ∧ ¬ target m)

theorem opportunity_implies_choice (m : Model) (h : PairOpportunity m) :
    PairChoice m := by
  intro x y hx hy hn b c
  rcases h x y hx hy hn b c with ⟨s, hs, ht, _⟩
  exact ⟨s, hs, ht⟩

theorem choice_implies_opposition (m : Model) (h : PairChoice m) :
    OppositionBridge m := by
  intro x y hx hy hn
  exact h x y hx hy hn true false

-- Local obstruction: one opposing scenario already suffices.
theorem opposite_sovereigns_impossible (m : Model) (x y : m.D) (s : m.S)
    (hx : Sovereign m x) (hy : Sovereign m y)
    (hwx : m.will x s = true) (hwy : m.will y s = false) : False := by
  have bad : (true : Bool) = false := calc
    true = m.will x s := hwx.symm
    _ = m.outcome s := hx s
    _ = m.will y s := (hy s).symm
    _ = false := hwy
  cases bad

theorem sovereigns_agree (m : Model) (x y : m.D)
    (hx : Sovereign m x) (hy : Sovereign m y) (s : m.S) :
    m.will x s = m.will y s :=
  (hx s).trans (hy s).symm

theorem universal_implies_pair_sovereignty (m : Model)
    (h : UniversalSovereignty m) : PairSovereignty m := by
  intro x y hx hy _
  exact ⟨h x hx, h y hy⟩

theorem opposition_pair_sovereignty_implies_unique (m : Model)
    (hE : ∃ x, m.E x) (ho : OppositionBridge m) (hs : PairSovereignty m) :
    ExactlyOne m := by
  classical
  refine ⟨hE, ?_⟩
  intro x y hx hy
  by_cases he : x = y
  · exact he
  · rcases ho x y hx hy he with ⟨s, hwx, hwy⟩
    rcases hs x y hx hy he with ⟨hsx, hsy⟩
    exact False.elim (opposite_sovereigns_impossible m x y s hsx hsy hwx hwy)

theorem unique_implies_pair_sovereignty (m : Model) (hu : ExactlyOne m) :
    PairSovereignty m := by
  intro x y hx hy hn
  exact False.elim (hn (hu.2 x y hx hy))

theorem unique_implies_opportunity (m : Model) (hu : ExactlyOne m) :
    PairOpportunity m := by
  intro x y hx hy hn
  exact False.elim (hn (hu.2 x y hx hy))

theorem unique_implies_choice (m : Model) (hu : ExactlyOne m) : PairChoice m :=
  opportunity_implies_choice m (unique_implies_opportunity m hu)

theorem unique_implies_opposition (m : Model) (hu : ExactlyOne m) : OppositionBridge m :=
  choice_implies_opposition m (unique_implies_choice m hu)

theorem opposition_iff_unique_under_sovereignty (m : Model)
    (hE : ∃ x, m.E x) (hs : UniversalSovereignty m) :
    OppositionBridge m ↔ ExactlyOne m :=
  ⟨fun ho => opposition_pair_sovereignty_implies_unique m hE ho
      (universal_implies_pair_sovereignty m hs), unique_implies_opposition m⟩

theorem choice_iff_unique_under_sovereignty (m : Model)
    (hE : ∃ x, m.E x) (hs : UniversalSovereignty m) :
    PairChoice m ↔ ExactlyOne m :=
  ⟨fun hc => (opposition_iff_unique_under_sovereignty m hE hs).1
      (choice_implies_opposition m hc), unique_implies_choice m⟩

theorem opportunity_iff_unique_under_sovereignty (m : Model)
    (hE : ∃ x, m.E x) (hs : UniversalSovereignty m) :
    PairOpportunity m ↔ ExactlyOne m :=
  ⟨fun hp => (choice_iff_unique_under_sovereignty m hE hs).1
      (opportunity_implies_choice m hp), unique_implies_opportunity m⟩

theorem pair_sovereignty_iff_unique_under_opposition (m : Model)
    (hE : ∃ x, m.E x) (ho : OppositionBridge m) :
    PairSovereignty m ↔ ExactlyOne m :=
  ⟨opposition_pair_sovereignty_implies_unique m hE ho,
    unique_implies_pair_sovereignty m⟩

-- Synchronized agents, each of whom can choose and realize either outcome.
def synchronized (D : Type) : Model where
  D := D
  S := Bool
  E := fun _ => True
  will := fun _ s => s
  outcome := fun s => s

def single : Model := synchronized Unit
def twinSync : Model := synchronized Bool

-- Independent choices (first two coordinates); arbitration (third).
-- The arbitration bit gives either agent priority, independently of choices.
def twinFree : Model where
  D := Bool
  S := Bool × Bool × Bool
  E := fun _ => True
  will := fun x s => if x then s.2.1 else s.1
  outcome := fun s => if s.2.2 then s.2.1 else s.1

-- One agent who may succeed or fail, regardless of its choice.
def singleFallible : Model where
  D := Unit
  S := Bool × Bool
  E := fun _ => True
  will := fun _ s => s.1
  outcome := fun s => s.2

theorem synchronized_base (D : Type) (d : D) : Base (synchronized D) := by
  constructor
  · exact ⟨d, True.intro⟩
  · intro x hx b
    exact ⟨b, rfl, rfl⟩

theorem synchronized_sovereign (D : Type) : UniversalSovereignty (synchronized D) := by
  intro x hx s
  rfl

theorem single_base : Base single := synchronized_base Unit ()
theorem twin_sync_base : Base twinSync := synchronized_base Bool false

theorem twin_free_base : Base twinFree := by
  constructor
  · exact ⟨false, True.intro⟩
  · intro x hx b
    change Bool at x
    cases x <;> exact ⟨(b, b, false), rfl, rfl⟩

theorem single_fallible_base : Base singleFallible := by
  constructor
  · exact ⟨(), True.intro⟩
  · intro x hx b
    exact ⟨(b, b), rfl, rfl⟩

theorem single_unique : ExactlyOne single := by
  refine ⟨single_base.existsE, ?_⟩
  intro x y hx hy
  change Unit at x
  change Unit at y
  cases x
  cases y
  rfl

theorem single_fallible_unique : ExactlyOne singleFallible := by
  refine ⟨single_fallible_base.existsE, ?_⟩
  intro x y hx hy
  change Unit at x
  change Unit at y
  cases x
  cases y
  rfl

theorem bool_distinct : (false : Bool) ≠ true := by
  intro he
  cases he

theorem twin_sync_not_unique : ¬ ExactlyOne twinSync := by
  intro hu
  exact bool_distinct (hu.2 false true True.intro True.intro)

theorem twin_free_not_unique : ¬ ExactlyOne twinFree := by
  intro hu
  exact bool_distinct (hu.2 false true True.intro True.intro)

theorem twin_free_pair_opportunity : PairOpportunity twinFree := by
  intro x y hx hy hn b c
  change Bool at x
  change Bool at y
  cases x <;> cases y
  · exact False.elim (hn rfl)
  · exact ⟨(b, c, false), rfl, rfl, rfl⟩
  · exact ⟨(c, b, true), rfl, rfl, rfl⟩
  · exact False.elim (hn rfl)

-- Both opposing agents can win, but in two distinct scenarios.
theorem twin_opposition_both_outcomes :
    ∃ x y : twinFree.D, twinFree.E x ∧ twinFree.E y ∧ x ≠ y ∧
      ∃ s t : twinFree.S, s ≠ t ∧
        twinFree.will x s = true ∧ twinFree.will y s = false ∧
        twinFree.will x t = true ∧ twinFree.will y t = false ∧
        twinFree.outcome s = true ∧ twinFree.outcome t = false := by
  refine ⟨false, true, True.intro, True.intro, bool_distinct,
    (true, false, false), (true, false, true), ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro he
  have hbad : (false : Bool) = true := congrArg (fun z : twinFree.S => z.2.2) he
  exact bool_distinct hbad

theorem twin_free_neither_sovereign :
    ∀ x : twinFree.D, ¬ Sovereign twinFree x := by
  intro x hs
  change Bool at x
  cases x
  · have hbad : (false : Bool) = true := hs (false, true, true)
    exact bool_distinct hbad
  · have hbad : (false : Bool) = true := hs (true, false, false)
    exact bool_distinct hbad

theorem single_fallible_not_sovereign : ¬ UniversalSovereignty singleFallible := by
  intro hs
  have hbad : (false : Bool) = true := hs () True.intro (false, true)
  exact bool_distinct hbad

theorem uniqueness_independent_under_opportunity :
    Indeterminate (fun m => Base m ∧ PairOpportunity m) ExactlyOne :=
  ⟨⟨single, ⟨single_base, unique_implies_opportunity single single_unique⟩, single_unique⟩,
    ⟨twinFree, ⟨twin_free_base, twin_free_pair_opportunity⟩, twin_free_not_unique⟩⟩

theorem uniqueness_independent_under_sovereignty :
    Indeterminate (fun m => Base m ∧ UniversalSovereignty m) ExactlyOne :=
  ⟨⟨single, ⟨single_base, synchronized_sovereign Unit⟩, single_unique⟩,
    ⟨twinSync, ⟨twin_sync_base, synchronized_sovereign Bool⟩, twin_sync_not_unique⟩⟩

theorem opportunity_independent_under_sovereignty :
    Indeterminate (fun m => Base m ∧ UniversalSovereignty m) PairOpportunity := by
  refine ⟨⟨single, ⟨single_base, synchronized_sovereign Unit⟩,
    unique_implies_opportunity single single_unique⟩,
    ⟨twinSync, ⟨twin_sync_base, synchronized_sovereign Bool⟩, ?_⟩⟩
  intro hp
  exact twin_sync_not_unique
    ((opportunity_iff_unique_under_sovereignty twinSync twin_sync_base.existsE
      (synchronized_sovereign Bool)).1 hp)

theorem sovereignty_independent_under_opportunity :
    Indeterminate (fun m => Base m ∧ PairOpportunity m) UniversalSovereignty := by
  refine ⟨⟨single, ⟨single_base, unique_implies_opportunity single single_unique⟩,
    synchronized_sovereign Unit⟩,
    ⟨twinFree, ⟨twin_free_base, twin_free_pair_opportunity⟩, ?_⟩⟩
  intro hs
  exact twin_free_neither_sovereign false (hs false True.intro)

-- Do not mistake the conditional equivalences for an unconditional
-- equivalence between uniqueness and universal sovereignty.
theorem uniqueness_does_not_imply_universal_sovereignty :
    ∃ m, Base m ∧ ExactlyOne m ∧ ¬ UniversalSovereignty m :=
  ⟨singleFallible, single_fallible_base, single_fallible_unique,
    single_fallible_not_sovereign⟩

#print axioms opportunity_implies_choice
#print axioms choice_implies_opposition
#print axioms opposite_sovereigns_impossible
#print axioms sovereigns_agree
#print axioms universal_implies_pair_sovereignty
#print axioms opposition_pair_sovereignty_implies_unique
#print axioms unique_implies_pair_sovereignty
#print axioms unique_implies_opportunity
#print axioms unique_implies_choice
#print axioms unique_implies_opposition
#print axioms opposition_iff_unique_under_sovereignty
#print axioms choice_iff_unique_under_sovereignty
#print axioms opportunity_iff_unique_under_sovereignty
#print axioms pair_sovereignty_iff_unique_under_opposition
#print axioms synchronized_base
#print axioms synchronized_sovereign
#print axioms single_base
#print axioms twin_sync_base
#print axioms twin_free_base
#print axioms single_fallible_base
#print axioms single_unique
#print axioms single_fallible_unique
#print axioms bool_distinct
#print axioms twin_sync_not_unique
#print axioms twin_free_not_unique
#print axioms twin_free_pair_opportunity
#print axioms twin_opposition_both_outcomes
#print axioms twin_free_neither_sovereign
#print axioms single_fallible_not_sovereign
#print axioms uniqueness_independent_under_opportunity
#print axioms uniqueness_independent_under_sovereignty
#print axioms opportunity_independent_under_sovereignty
#print axioms sovereignty_independent_under_opportunity
#print axioms uniqueness_does_not_imply_universal_sovereignty

end OIT.IndependentAgencyAudit

#eval Lean.versionString

/-!
Standalone semantic audit of agreement, optimality, and numerical identity.
D, S, and G are first-order sorts (agents, situations, and ends).
Boolean choices are a two-element outcome sort. Functions are ordinary
first-order function symbols. Quantification over Model is metatheoretic.
"Necessary" means universal over the represented situations, not modal
necessity. Perfect ends and optimal choices are abstract predicates;
this file does not claim to capture every Thomistic account of goodness.
-/
namespace OIT.NecessaryAgreementAudit

structure Model where
  D : Type
  S : Type
  G : Type
  E : D → Prop
  perfect : G → Prop
  aim : D → G
  optimal : S → Bool → Prop
  will : D → S → Bool
  outcome : S → Bool

def ExactlyOne (m : Model) : Prop :=
  (∃ x, m.E x) ∧ ∀ x y, m.E x → m.E y → x = y

def UniqueGood (m : Model) : Prop :=
  (∃ g, m.perfect g) ∧ ∀ g h, m.perfect g → m.perfect h → g = h

def UniqueOptimum (m : Model) : Prop :=
  ∀ s, (∃ b, m.optimal s b) ∧
    ∀ b c, m.optimal s b → m.optimal s c → b = c

def Agreement (m : Model) : Prop :=
  ∀ x y, m.E x → m.E y → ∀ s, m.will x s = m.will y s

def GoalAgreement (m : Model) : Prop :=
  ∀ x y, m.E x → m.E y → m.aim x = m.aim y

def Sovereignty (m : Model) : Prop :=
  ∀ x, m.E x → ∀ s, m.will x s = m.outcome s

structure Base (m : Model) : Prop where
  existsE : ∃ x, m.E x
  uniqueGood : UniqueGood m
  aimsPerfect : ∀ x, m.E x → m.perfect (m.aim x)
  uniqueOptimum : UniqueOptimum m
  willsOptimal : ∀ x, m.E x → ∀ s, m.optimal s (m.will x s)
  outcomesOptimal : ∀ s, m.optimal s (m.outcome s)
  bothOptimal : ∀ b : Bool, ∃ s, m.optimal s b

-- Three optional identity bridges. None is part of Base.
def ProfileInjective (m : Model) : Prop :=
  ∀ x y, m.E x → m.E y →
    (∀ s, m.will x s = m.will y s) → x = y

def GoalInjective (m : Model) : Prop :=
  ∀ x y, m.E x → m.E y → m.aim x = m.aim y → x = y

def Separation (m : Model) : Prop :=
  ∀ x y, m.E x → m.E y → x ≠ y →
    ∃ s, m.will x s ≠ m.will y s

def Indeterminate (base target : Model → Prop) : Prop :=
  (∃ m, base m ∧ target m) ∧ (∃ m, base m ∧ ¬ target m)

theorem agreement_of_optimality (m : Model) (h : Base m) : Agreement m := by
  intro x y hx hy s
  exact (h.uniqueOptimum s).2 _ _ (h.willsOptimal x hx s) (h.willsOptimal y hy s)

theorem agreement_of_good (m : Model) (h : Base m) : GoalAgreement m := by
  intro x y hx hy
  exact h.uniqueGood.2 _ _ (h.aimsPerfect x hx) (h.aimsPerfect y hy)

theorem sovereignty_of_optimality (m : Model) (h : Base m) : Sovereignty m := by
  intro x hx s
  exact (h.uniqueOptimum s).2 _ _ (h.willsOptimal x hx s) (h.outcomesOptimal s)

theorem sovereignty_implies_agreement (m : Model) (h : Sovereignty m) : Agreement m := by
  intro x y hx hy s
  exact (h x hx s).trans (h y hy s).symm

theorem each_choice_realized (m : Model) (h : Base m) (x : m.D) (hx : m.E x)
    (b : Bool) : ∃ s, m.will x s = b ∧ m.outcome s = b := by
  rcases h.bothOptimal b with ⟨s, hs⟩
  exact ⟨s, (h.uniqueOptimum s).2 _ _ (h.willsOptimal x hx s) hs,
    (h.uniqueOptimum s).2 _ _ (h.outcomesOptimal s) hs⟩

theorem nonconstant_will (m : Model) (h : Base m) (x : m.D) (hx : m.E x) :
    ∃ s t, m.will x s ≠ m.will x t := by
  rcases each_choice_realized m h x hx false with ⟨s, hs, _⟩
  rcases each_choice_realized m h x hx true with ⟨t, ht, _⟩
  refine ⟨s, t, ?_⟩
  intro he
  have bad : (false : Bool) = true := hs.symm.trans (he.trans ht)
  cases bad

theorem profile_injective_implies_unique (m : Model) (h : Base m)
    (hi : ProfileInjective m) : ExactlyOne m := by
  refine ⟨h.existsE, ?_⟩
  intro x y hx hy
  exact hi x y hx hy (agreement_of_optimality m h x y hx hy)

theorem unique_implies_profile_injective (m : Model) (h : ExactlyOne m) :
    ProfileInjective m := by
  intro x y hx hy _
  exact h.2 x y hx hy

theorem profile_injective_iff_unique (m : Model) (h : Base m) :
    ProfileInjective m ↔ ExactlyOne m :=
  ⟨profile_injective_implies_unique m h, unique_implies_profile_injective m⟩

theorem goal_injective_implies_unique (m : Model) (h : Base m)
    (hi : GoalInjective m) : ExactlyOne m := by
  refine ⟨h.existsE, ?_⟩
  intro x y hx hy
  exact hi x y hx hy (agreement_of_good m h x y hx hy)

theorem unique_implies_goal_injective (m : Model) (h : ExactlyOne m) :
    GoalInjective m := by
  intro x y hx hy _
  exact h.2 x y hx hy

theorem goal_injective_iff_unique (m : Model) (h : Base m) :
    GoalInjective m ↔ ExactlyOne m :=
  ⟨goal_injective_implies_unique m h, unique_implies_goal_injective m⟩

theorem separation_implies_profile_injective (m : Model) (h : Separation m) :
    ProfileInjective m := by
  classical
  intro x y hx hy ha
  by_cases he : x = y
  · exact he
  · rcases h x y hx hy he with ⟨s, hs⟩
    exact False.elim (hs (ha s))

theorem profile_injective_implies_separation (m : Model) (h : ProfileInjective m) :
    Separation m := by
  classical
  intro x y hx hy hn
  by_cases hsep : ∃ s, m.will x s ≠ m.will y s
  · exact hsep
  · have ha : ∀ s, m.will x s = m.will y s := by
      intro s
      by_cases he : m.will x s = m.will y s
      · exact he
      · exact False.elim (hsep ⟨s, he⟩)
    exact False.elim (hn (h x y hx hy ha))

theorem separation_iff_profile_injective (m : Model) :
    Separation m ↔ ProfileInjective m :=
  ⟨separation_implies_profile_injective m, profile_injective_implies_separation m⟩

theorem separation_iff_unique (m : Model) (h : Base m) :
    Separation m ↔ ExactlyOne m :=
  (separation_iff_profile_injective m).trans (profile_injective_iff_unique m h)

-- A common end, two situations, and a unique (nonconstant) optimum.
def family (D : Type) : Model where
  D := D
  S := Bool
  G := Bool
  E := fun _ => True
  perfect := fun g => g = true
  aim := fun _ => true
  optimal := fun s b => b = s
  will := fun _ s => s
  outcome := fun s => s

def single : Model := family Unit
def twin : Model := family Bool

theorem family_base (D : Type) (d : D) : Base (family D) := by
  constructor
  · exact ⟨d, True.intro⟩
  · constructor
    · exact ⟨true, rfl⟩
    · intro g k hg hk
      exact hg.trans hk.symm
  · intro x hx
    rfl
  · intro s
    constructor
    · exact ⟨s, rfl⟩
    · intro b c hb hc
      exact hb.trans hc.symm
  · intro x hx s
    rfl
  · intro s
    rfl
  · intro b
    exact ⟨b, rfl⟩

theorem single_base : Base single := family_base Unit ()
theorem twin_base : Base twin := family_base Bool false

theorem single_unique : ExactlyOne single := by
  refine ⟨single_base.existsE, ?_⟩
  intro x y hx hy
  change Unit at x
  change Unit at y
  cases x
  cases y
  rfl

theorem twin_distinct : (false : twin.D) ≠ (true : twin.D) := by
  intro he
  change (false : Bool) = true at he
  cases he

theorem twin_not_unique : ¬ ExactlyOne twin := by
  intro hu
  exact twin_distinct (hu.2 false true True.intro True.intro)

theorem twin_rich_counterexample :
    Base twin ∧ Agreement twin ∧ GoalAgreement twin ∧ Sovereignty twin ∧
    ¬ ExactlyOne twin :=
  ⟨twin_base, agreement_of_optimality twin twin_base,
    agreement_of_good twin twin_base, sovereignty_of_optimality twin twin_base,
    twin_not_unique⟩

theorem twin_choices_nonconstant :
    ∀ x, twin.E x → ∃ s t, twin.will x s ≠ twin.will x t := by
  intro x hx
  exact nonconstant_will twin twin_base x hx

theorem uniqueness_independent : Indeterminate Base ExactlyOne :=
  ⟨⟨single, single_base, single_unique⟩, ⟨twin, twin_base, twin_not_unique⟩⟩

theorem uniqueness_independent_under_agreement :
    Indeterminate (fun m => Base m ∧ Agreement m ∧ GoalAgreement m ∧ Sovereignty m)
      ExactlyOne := by
  refine ⟨?_, ?_⟩
  · exact ⟨single, ⟨single_base, agreement_of_optimality single single_base,
      agreement_of_good single single_base, sovereignty_of_optimality single single_base⟩,
      single_unique⟩
  · exact ⟨twin, ⟨twin_base, agreement_of_optimality twin twin_base,
      agreement_of_good twin twin_base, sovereignty_of_optimality twin twin_base⟩,
      twin_not_unique⟩

theorem profile_injectivity_independent : Indeterminate Base ProfileInjective :=
  ⟨⟨single, single_base, unique_implies_profile_injective single single_unique⟩,
    ⟨twin, twin_base, fun hi => twin_not_unique (profile_injective_implies_unique twin twin_base hi)⟩⟩

theorem goal_injectivity_independent : Indeterminate Base GoalInjective :=
  ⟨⟨single, single_base, unique_implies_goal_injective single single_unique⟩,
    ⟨twin, twin_base, fun hi => twin_not_unique (goal_injective_implies_unique twin twin_base hi)⟩⟩

theorem separation_independent : Indeterminate Base Separation :=
  ⟨⟨single, single_base, (separation_iff_unique single single_base).2 single_unique⟩,
    ⟨twin, twin_base, fun hs => twin_not_unique ((separation_iff_unique twin twin_base).1 hs)⟩⟩


-- Audit all theorem dependencies.
#print axioms agreement_of_optimality
#print axioms agreement_of_good
#print axioms sovereignty_of_optimality
#print axioms sovereignty_implies_agreement
#print axioms each_choice_realized
#print axioms nonconstant_will
#print axioms profile_injective_implies_unique
#print axioms unique_implies_profile_injective
#print axioms profile_injective_iff_unique
#print axioms goal_injective_implies_unique
#print axioms unique_implies_goal_injective
#print axioms goal_injective_iff_unique
#print axioms separation_implies_profile_injective
#print axioms profile_injective_implies_separation
#print axioms separation_iff_profile_injective
#print axioms separation_iff_unique
#print axioms family_base
#print axioms single_base
#print axioms twin_base
#print axioms single_unique
#print axioms twin_distinct
#print axioms twin_not_unique
#print axioms twin_rich_counterexample
#print axioms twin_choices_nonconstant
#print axioms uniqueness_independent
#print axioms uniqueness_independent_under_agreement
#print axioms profile_injectivity_independent
#print axioms goal_injectivity_independent
#print axioms separation_independent

#eval Lean.versionString

end OIT.NecessaryAgreementAudit


/-! Integrated semantic audit, phase 1.
The earlier source and six subsequent verified modules are retained verbatim
(except their redundant imports). All reducts below share ONE object domain,
ONE E predicate, one dependence/grounding/participation/limitation relation,
one content/ability encoding, and one choice/outcome function. The typed
feature and higher metatheoretic definability experiments are NOT asserted
as conjuncts. StrongBase.UniqueGlobal and independent pair choice are not
assumed, because they would prejudge the tested conclusion in this setting.
This is a candidate for compilation, not a claim of verified output.
-/
namespace OIT.UnifiedMetaphysicsAudit
open OIT
open OIT.SimplicityTest (Root Simple StrictParts star emptyParts)
open OIT.ThomisticAudit (EsseBase ExactlyOne ActualizationBase twin twinEsse starEsse)

abbrev DA := OIT.DivineAttributesAudit.Model
abbrev ML := OIT.MutualLimitationAudit.Model
abbrev PL := OIT.PlenitudeAudit.Model
abbrev CC := OIT.CausalCompetitionAudit.Model
abbrev IA := OIT.IndependentAgencyAudit.Model
abbrev NA := OIT.NecessaryAgreementAudit.Model

-- Common first-order interpretation of the shared vocabulary.
def contentTrue (p : Bool × Bool) : Prop := p.2 = p.1
def ability (m : OIT.Model) (E : m.D → Prop) (x : m.D) (_ : Bool × Bool) : Prop := E x
def chosen (m : OIT.Model) (_ : m.D) (s : Bool) : Bool := s
def result (s : Bool) : Bool := s
def quality (m : OIT.Model) (E : m.D → Prop) (_ : Bool) (x : m.D) : Prop := E x

def divine (m : OIT.Model) (E : m.D → Prop) : DA where
  D := m.D
  C := Bool × Bool
  E := E
  good := E
  eternal := E
  immutable := E
  fact := contentTrue
  powerTarget := fun _ => True
  willTarget := contentTrue
  knows := fun _ p => contentTrue p
  can := ability m E
  wills := fun x p => p.2 = chosen m x p.1

def limitation (m : OIT.Model) (E : m.D → Prop) : ML where
  D := m.D
  C := Bool × Bool
  E := E
  unlimited := E
  perfect := E
  admissible := fun _ => True
  can := ability m E
  limits := m.R

def plenitude (m : OIT.Model) (E : m.D → Prop) : PL where
  D := m.D
  P := Bool
  E := E
  good := fun _ => True
  has := fun x p => quality m E p x
  grounds := m.R

def competition (m : OIT.Model) (E : m.D → Prop) : CC where
  D := m.D
  P := Bool
  E := E
  can := fun x p b => ability m E x (p,b)
  wills := fun x p b => b = chosen m x p
  realizes := fun x p b => E x ∧ b = chosen m x p
  actual := fun p b => b = result p

def agency (m : OIT.Model) (E : m.D → Prop) : IA where
  D := m.D
  S := Bool
  E := E
  will := chosen m
  outcome := result

def agreement (m : OIT.Model) (E : m.D → Prop) : NA where
  D := m.D
  S := Bool
  G := Bool
  E := E
  perfect := fun g => g = true
  aim := fun _ => true
  optimal := fun s b => b = s
  will := chosen m
  outcome := result

-- A concrete common schema, sufficient for all the selected reducts.
-- The following is a class of models, not an extra axiom of Lean.
structure Common (m : OIT.Model) (E : m.D → Prop) : Prop where
  early : EsseBase m E (fun x => ¬ E x) (fun _ _ => False)
    (fun _ _ => False) (fun _ _ => False) m.R
  sphereAll : ∀ x, m.sphere x
  edge : ∀ x y, m.R x y ↔ E x ∧ ¬ E y
  receiver : ∃ x, ¬ E x

-- This is the actual conjunction being audited. No uniqueness bridge is
-- inserted. The same E, R, K and quality interpretation is used throughout.
structure UnifiedBase (m : OIT.Model) (E : m.D → Prop) : Prop where
  esse : EsseBase m E (fun x => ¬ E x) (fun _ _ => False)
    (fun _ _ => False) (fun _ _ => False) m.R
  actualization : ActualizationBase m (fun x => ¬ E x) m.R
  participationSound : ParticipationAudit.Sound m E m.R
  participationUniversal : ParticipationAudit.Universal m E m.R
  participationTotal : ParticipationAudit.Total m E m.R
  receiver : ∃ x, ParticipationAudit.Receiver m E x
  unum : UnumAnalogyAudit.AuditBase m E m.sphere (fun _ => False) (fun x => ¬ E x)
    (UnumAnalogyAudit.tierCompare E) (UnumAnalogyAudit.Focal m E) (quality m E)
  divine : DivineAttributesAudit.Base (divine m E)
  limitation : MutualLimitationAudit.RichBase (limitation m E)
  plenitude : PlenitudeAudit.Base (plenitude m E)
  competition : CausalCompetitionAudit.Base (competition m E)
  agencyBase : IndependentAgencyAudit.Base (agency m E)
  sovereignty : IndependentAgencyAudit.UniversalSovereignty (agency m E)
  agreement : NecessaryAgreementAudit.Base (agreement m E)

-- Reuse the early actual source definitions; do not redefine EsseBase.
theorem common_of_old (m : OIT.Model) (E : m.D → Prop)
    (old : EsseBase m E (fun _ => False) (fun _ _ => False)
      (fun _ _ => False) (fun _ _ => False) (fun _ _ => False))
    (hs : ∀ x, m.sphere x) (he : ∀ x y, m.R x y ↔ E x ∧ ¬ E y)
    (hr : ∃ x, ¬ E x) : Common m E := by
  rcases old with ⟨hb,hcov,hparts,hex,hroot,hsimple,_⟩
  refine ⟨?_,hs,he,hr⟩
  refine ⟨hb,hcov,hparts,hex,hroot,?_,?_⟩
  · intro x hx
    exact ⟨(hsimple x hx).1, fun hn => hn hx⟩
  · intro x y hx hy
    exact ⟨fun h => h, fun h => h, fun h => ((he x y).1 h).2 hy⟩

theorem exists_esse (m : OIT.Model) (E : m.D → Prop) (h : Common m E) : ∃ x, E x :=
  h.early.2.2.2.1

theorem common_edge_nonempty (m : OIT.Model) (E : m.D → Prop) (h : Common m E) :
    ∃ x y, m.R x y := by
  obtain ⟨x,hx⟩ := exists_esse m E h
  obtain ⟨y,hy⟩ := h.receiver
  exact ⟨x,y,(h.edge x y).2 ⟨hx,hy⟩⟩

theorem common_actualization (m : OIT.Model) (E : m.D → Prop) (h : Common m E) :
    ActualizationBase m (fun x => ¬ E x) m.R := by
  exact ⟨fun _ _ hr => hr, fun x y hr => ((h.edge x y).1 hr).2,
    common_edge_nonempty m E h⟩

theorem common_participation_sound (m : OIT.Model) (E : m.D → Prop) (h : Common m E) :
    ParticipationAudit.Sound m E m.R := by
  intro x y hr
  obtain ⟨hx,hy⟩ := (h.edge x y).1 hr
  exact ⟨hx,⟨h.sphereAll y,hy⟩,hr⟩

theorem common_participation_universal (m : OIT.Model) (E : m.D → Prop) (h : Common m E) :
    ParticipationAudit.Universal m E m.R := by
  intro x y hx hy
  exact (h.edge x y).2 ⟨hx,hy.2⟩

theorem common_participation_total (m : OIT.Model) (E : m.D → Prop) (h : Common m E) :
    ParticipationAudit.Total m E m.R := by
  obtain ⟨x,hx⟩ := exists_esse m E h
  intro y hy
  exact ⟨x,common_participation_universal m E h x y hx hy⟩

theorem common_receiver (m : OIT.Model) (E : m.D → Prop) (h : Common m E) :
    ∃ x, ParticipationAudit.Receiver m E x := by
  obtain ⟨x,hx⟩ := h.receiver
  exact ⟨x,h.sphereAll x,hx⟩

theorem common_unum (m : OIT.Model) (E : m.D → Prop) (h : Common m E) :
    UnumAnalogyAudit.AuditBase m E m.sphere (fun _ => False) (fun x => ¬ E x)
      (UnumAnalogyAudit.tierCompare E) (UnumAnalogyAudit.Focal m E) (quality m E) := by
  obtain ⟨hu,hp,hg,hd,_,hs,ht,hself,hh⟩ :=
    UnumAnalogyAudit.canonical_audit m E h.early.1.1 h.early.2.2.2.2.1 h.early.2.1
      (common_participation_universal m E h) (common_receiver m E h)
  exact ⟨hu,hp,hg,hd,fun _ _ hx => hx,hs,ht,hself,hh⟩

theorem common_divine (m : OIT.Model) (E : m.D → Prop) (h : Common m E) :
    DivineAttributesAudit.Base (divine m E) := by
  refine ⟨exists_esse m E h,?_⟩
  intro x hx
  exact ⟨hx,hx,hx,fun _ => Iff.rfl,fun _ => ⟨fun _ => True.intro,fun _ => hx⟩,
    fun _ => Iff.rfl⟩

theorem common_limitation (m : OIT.Model) (E : m.D → Prop) (h : Common m E) :
    MutualLimitationAudit.RichBase (limitation m E) := by
  refine ⟨?_,common_edge_nonempty m E h⟩
  refine ⟨exists_esse m E h,?_,?_,?_⟩
  · intro x hx; exact ⟨hx,hx⟩
  · intro x p hx hp; exact hx
  · intro x y hr
    exact ⟨(false,false),True.intro,((h.edge x y).1 hr).2⟩

theorem common_plenitude (m : OIT.Model) (E : m.D → Prop) (h : Common m E) :
    PlenitudeAudit.Base (plenitude m E) := by
  refine ⟨exists_esse m E h,?_,?_,?_,?_,?_⟩
  · intro x p hx hp; exact hx
  · intro x y hx hy; exact (h.edge x y).2 ⟨hx,hy⟩
  · intro x y hy hr; exact ((h.edge x y).1 hr).2 hy
  · exact ⟨h.early.1.1.1,h.early.1.1.2.1⟩
  · obtain ⟨y,hy⟩ := h.receiver
    exact ⟨y,false,hy,True.intro,hy⟩

theorem common_competition (m : OIT.Model) (E : m.D → Prop) (h : Common m E) :
    CausalCompetitionAudit.Base (competition m E) := by
  constructor
  · exact exists_esse m E h
  · exact ⟨true,True.intro⟩
  · intro x p b hx; exact hx
  · intro x p b hx hw; exact ⟨hx,hw⟩
  · intro x p b hr; exact hr.2
  · intro p ht hf
    change (true : Bool) = p at ht
    change (false : Bool) = p at hf
    have hn : (false : Bool) = true := hf.trans ht.symm
    cases hn
  · obtain ⟨x,hx⟩ := exists_esse m E h
    exact ⟨x,true,hx,rfl⟩

theorem common_agency (m : OIT.Model) (E : m.D → Prop) (h : Common m E) :
    IndependentAgencyAudit.Base (agency m E) := by
  constructor
  · exact exists_esse m E h
  · intro x hx b; exact ⟨b,rfl,rfl⟩

theorem common_sovereignty (m : OIT.Model) (E : m.D → Prop) :
    IndependentAgencyAudit.UniversalSovereignty (agency m E) := by
  intro x hx s; rfl

theorem common_agreement (m : OIT.Model) (E : m.D → Prop) (h : Common m E) :
    NecessaryAgreementAudit.Base (agreement m E) := by
  constructor
  · exact exists_esse m E h
  · exact ⟨⟨true,rfl⟩,fun g k hg hk => hg.trans hk.symm⟩
  · intro x hx; rfl
  · intro s; exact ⟨⟨s,rfl⟩,fun b c hb hc => hb.trans hc.symm⟩
  · intro x hx s; rfl
  · intro s; rfl
  · intro b; exact ⟨b,rfl⟩

theorem common_unified (m : OIT.Model) (E : m.D → Prop) (h : Common m E) : UnifiedBase m E :=
  ⟨h.early,common_actualization m E h,common_participation_sound m E h,
    common_participation_universal m E h,common_participation_total m E h,
    common_receiver m E h,common_unum m E h,common_divine m E h,
    common_limitation m E h,common_plenitude m E h,common_competition m E h,
    common_agency m E h,common_sovereignty m E,common_agreement m E h⟩

theorem star_common : Common star starEsse := by
  apply common_of_old star starEsse ThomisticAudit.star_esse_base
  · intro x; exact True.intro
  · intro x y; rfl
  · exact ⟨(1 : Fin 3), (show (1 : Fin 3) ≠ 0 from by decide)⟩

theorem twin_common : Common twin twinEsse := by
  apply common_of_old twin twinEsse ThomisticAudit.twin_esse_base
  · intro x; exact True.intro
  · intro x y
    constructor
    · intro h; exact ⟨h.1,fun hy => hy h.2⟩
    · intro h; exact ⟨h.1,not_not.mp h.2⟩
  · exact ⟨2,fun h => h rfl⟩

theorem star_unified : UnifiedBase star starEsse := common_unified star starEsse star_common

theorem twin_unified : UnifiedBase twin twinEsse := common_unified twin twinEsse twin_common

theorem unified_uniqueness_independent :
    (∃ (m : OIT.Model) (E : m.D → Prop), UnifiedBase m E ∧ ExactlyOne m E) ∧
    (∃ (m : OIT.Model) (E : m.D → Prop), UnifiedBase m E ∧ ¬ ExactlyOne m E) :=
  ⟨⟨star,starEsse,star_unified,ThomisticAudit.star_unique⟩,
   ⟨twin,twinEsse,twin_unified,ThomisticAudit.twin_not_unique⟩⟩

theorem twin_nonvacuous : UnifiedBase twin twinEsse ∧
    (∃ x y z : twin.D, twinEsse x ∧ twinEsse y ∧ x ≠ y ∧ ¬ twinEsse z ∧
      twin.R x z ∧ twin.R y z ∧ ¬ twin.R x y ∧ ¬ twin.R y x) := by
  refine ⟨twin_unified,0,1,2,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact (by decide : (0 : Fin 3) ≠ 2)
  · exact (by decide : (1 : Fin 3) ≠ 2)
  · exact (by decide : (0 : Fin 3) ≠ 1)
  · exact fun h => h rfl
  · exact ⟨(by decide : (0 : Fin 3) ≠ 2),rfl⟩
  · exact ⟨(by decide : (1 : Fin 3) ≠ 2),rfl⟩
  · intro h; exact (by decide : (1 : Fin 3) ≠ 2) h.2
  · intro h; exact (by decide : (0 : Fin 3) ≠ 2) h.2

-- The same two objects jointly satisfy the exact recent six bases, not
-- merely separately chosen models. These additional bridge tests use the
-- original theorem statements and not newly weakened substitutes.
theorem twin_no_pair_opportunity : ¬ IndependentAgencyAudit.PairOpportunity (agency twin twinEsse) := by
  intro h
  have hn := h (0 : Fin 3) (1 : Fin 3)
    (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
    (by decide : (0 : Fin 3) ≠ 1) true false
  obtain ⟨s,hs,ht,_⟩ := hn
  have he : (true : Bool) = false := hs.symm.trans ht
  cases he

theorem twin_agreement : NecessaryAgreementAudit.Agreement (agreement twin twinEsse) :=
  NecessaryAgreementAudit.agreement_of_optimality _ twin_unified.agreement

theorem twin_no_exclusive_ground : ¬ PlenitudeAudit.ExclusiveGround (plenitude twin twinEsse) := by
  intro h
  have h0 : (0 : Fin 3) ≠ 2 := by decide
  have h1 : (1 : Fin 3) ≠ 2 := by decide
  have he := h (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) h0 h1
    ⟨h0,rfl⟩ ⟨h1,rfl⟩
  exact (by decide : (0 : Fin 3) ≠ 1) he

end OIT.UnifiedMetaphysicsAudit

#print axioms OIT.UnifiedMetaphysicsAudit.common_of_old
#print axioms OIT.UnifiedMetaphysicsAudit.exists_esse
#print axioms OIT.UnifiedMetaphysicsAudit.common_edge_nonempty
#print axioms OIT.UnifiedMetaphysicsAudit.common_actualization
#print axioms OIT.UnifiedMetaphysicsAudit.common_participation_sound
#print axioms OIT.UnifiedMetaphysicsAudit.common_participation_universal
#print axioms OIT.UnifiedMetaphysicsAudit.common_participation_total
#print axioms OIT.UnifiedMetaphysicsAudit.common_receiver
#print axioms OIT.UnifiedMetaphysicsAudit.common_unum
#print axioms OIT.UnifiedMetaphysicsAudit.common_divine
#print axioms OIT.UnifiedMetaphysicsAudit.common_limitation
#print axioms OIT.UnifiedMetaphysicsAudit.common_plenitude
#print axioms OIT.UnifiedMetaphysicsAudit.common_competition
#print axioms OIT.UnifiedMetaphysicsAudit.common_agency
#print axioms OIT.UnifiedMetaphysicsAudit.common_sovereignty
#print axioms OIT.UnifiedMetaphysicsAudit.common_agreement
#print axioms OIT.UnifiedMetaphysicsAudit.common_unified
#print axioms OIT.UnifiedMetaphysicsAudit.star_common
#print axioms OIT.UnifiedMetaphysicsAudit.twin_common
#print axioms OIT.UnifiedMetaphysicsAudit.star_unified
#print axioms OIT.UnifiedMetaphysicsAudit.twin_unified
#print axioms OIT.UnifiedMetaphysicsAudit.unified_uniqueness_independent
#print axioms OIT.UnifiedMetaphysicsAudit.twin_nonvacuous
#print axioms OIT.UnifiedMetaphysicsAudit.twin_no_pair_opportunity
#print axioms OIT.UnifiedMetaphysicsAudit.twin_agreement
#print axioms OIT.UnifiedMetaphysicsAudit.twin_no_exclusive_ground
#eval Lean.versionString

/-! Phase II: a common expansion of the verified Phase I models.
The qualitative profile is the two-class quotient (E / non-E).
The feature codes are predicates on Bool in the metatheory, reified as
objects of a feature sort; the object-language formulas are first order.
Fact grounding uses a separate, three-element fact domain: two possible
primitive witnesses and a shared distinction token. This deliberately
coarse token is not an injective coding of distinct unordered pairs.
The structural result is for the explicit unary/binary reduct below,
without arbitrary named object parameters. No claim of grounding adequacy
beyond the stated witness conditions is made.
-/
namespace OIT.UnifiedMetaphysicsPhase2
open OIT
open OIT.UnifiedMetaphysicsAudit (Common UnifiedBase common_of_old common_unified exists_esse)
open OIT.ThomisticAudit (ExactlyOne twin twinEsse starEsse)
open OIT.SimplicityTest (star)
open OIT.PropertyCompletenessAudit (Pullback BooleanClosed Extensional InvariantComplete)
open OIT.GroundingAdequacyAudit (GroundSound GroundTotal EqualProfiles ProfileRespects ProfileInvariant)
open OIT.RelationalGroundingAudit (JointInvariant Grid flipFirst flipSecond splitGround)
open OIT.ImplicitDefinabilityAudit (GridDomain gridModel gridEsse liftGround OITExpansion ImplicitUnique overlapGround)
open OIT.StructuralIndiscernibilityAudit (SFormula SEval Scoped swapRoot)

noncomputable def profile (m : OIT.Model) (E : m.D → Prop) (x : m.D) : Bool := by
  classical
  exact if E x then false else true

theorem profile_of_esse (m : OIT.Model) (E : m.D → Prop) (x : m.D) (hx : E x) :
    profile m E x = false := by
  simp [profile, hx]

theorem profile_of_receiver (m : OIT.Model) (E : m.D → Prop) (x : m.D) (hx : ¬ E x) :
    profile m E x = true := by
  simp [profile, hx]

theorem profiles_equal (m : OIT.Model) (E : m.D → Prop) : EqualProfiles E (profile m E) := by
  intro x y hx hy
  exact (profile_of_esse m E x hx).trans (profile_of_esse m E y hy).symm

theorem profile_respects (m : OIT.Model) (E : m.D → Prop) : ProfileRespects E (profile m E) := by
  classical
  intro x y he
  constructor
  · intro hx
    by_cases hy : E y
    · exact hy
    · have hc : (false : Bool) = true := (profile_of_esse m E x hx).symm.trans
        (he.trans (profile_of_receiver m E y hy))
      cases hc
  · intro hy
    by_cases hx : E x
    · exact hx
    · have hc : (true : Bool) = false := (profile_of_receiver m E x hx).symm.trans
        (he.trans (profile_of_esse m E y hy))
      cases hc

theorem qualitative_complete (m : OIT.Model) (E : m.D → Prop) (h : Common m E) :
    BooleanClosed (Pullback (profile m E)) ∧ Extensional (Pullback (profile m E)) ∧
    InvariantComplete (Pullback (profile m E)) (fun x y => profile m E x = profile m E y) := by
  obtain ⟨a,ha⟩ := exists_esse m E h
  obtain ⟨d,hd⟩ := h.receiver
  let r : Bool → m.D := fun b => if b then d else a
  have hr : ∀ b, profile m E (r b) = b := by
    intro b
    cases b
    · exact profile_of_esse m E a ha
    · exact profile_of_receiver m E d hd
  exact ⟨PropertyCompletenessAudit.pullback_boolean _,
    PropertyCompletenessAudit.pullback_extensional _ r hr,
    PropertyCompletenessAudit.pullback_complete _ r hr⟩

theorem common_no_regress (m : OIT.Model) (E : m.D → Prop) (h : Common m E) :
    ¬ Extension.HasRegress m := by
  rintro ⟨f,hf⟩
  exact ((h.edge (f 2) (f 1)).1 (hf 1)).2 ((h.edge (f 1) (f 0)).1 (hf 0)).1

-- Exact older IdentityDemand predicate, with two available primitive facts.
-- The fact model is a separate use of the verified twin dependence graph.
abbrev facts : OIT.Model := twin

def token {X : Type} (_ _ : X) : facts.D := (2 : Fin 3)

def factLift {X : Type} (H : Bool → X → X → Prop) (g : facts.D) (x y : X) : Prop :=
  (g = (0 : Fin 3) ∧ H false x y) ∨ (g = (1 : Fin 3) ∧ H true x y)

theorem fact_sound {X : Type} (E : X → Prop) (H : Bool → X → X → Prop)
    (hs : GroundSound E H) : GroundSound E (factLift H) := by
  intro g x y hg
  rcases hg with h | h
  · exact hs false x y h.2
  · exact hs true x y h.2

theorem fact_demand {X : Type} (E : X → Prop) (H : Bool → X → X → Prop)
    (ht : GroundTotal E H) : IdentityGroundingAudit.IdentityDemand facts E token (factLift H) := by
  intro x y hx hy hn
  obtain ⟨g,hg⟩ := ht x y hx hy hn
  cases g
  · exact ⟨(0 : Fin 3), Or.inl ⟨rfl,hg⟩, ⟨by decide,rfl⟩⟩
  · exact ⟨(1 : Fin 3), Or.inr ⟨rfl,hg⟩, ⟨by decide,rfl⟩⟩

theorem facts_no_regress : ¬ Extension.HasRegress facts :=
  common_no_regress twin twinEsse UnifiedMetaphysicsAudit.twin_common

-- Automorphisms of the explicit expanded reduct, not of every conceivable
-- enrichment by haecceities or named objects.
structure Symmetry (m : OIT.Model) (E : m.D → Prop)
    (H : Bool → m.D → m.D → Prop) (s : m.D → m.D) : Prop where
  injective : Function.Injective s
  surjective : Function.Surjective s
  preservesE : ∀ x, E x ↔ E (s x)
  joint : JointInvariant s H

def Orbit (m : OIT.Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop) : Prop :=
  ∀ x y, E x → E y → ∃ s, Symmetry m E H s ∧ s x = y

theorem sym_id (m : OIT.Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop) :
    Symmetry m E H id := ⟨fun _ _ h => h,fun x => ⟨x,rfl⟩,fun _ => Iff.rfl,fun _ _ _ => Iff.rfl⟩

theorem sym_comp {m : OIT.Model} {E : m.D → Prop} {H : Bool → m.D → m.D → Prop}
    {s t : m.D → m.D} (hs : Symmetry m E H s) (ht : Symmetry m E H t) :
    Symmetry m E H (fun x => t (s x)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y h; exact hs.injective (ht.injective h)
  · intro y
    obtain ⟨a,ha⟩ := ht.surjective y
    obtain ⟨b,hb⟩ := hs.surjective a
    exact ⟨b,(congrArg t hb).trans ha⟩
  · intro x; exact (hs.preservesE x).trans (ht.preservesE (s x))
  · intro g x y; exact (hs.joint g x y).trans (ht.joint g (s x) (s y))

theorem sym_invol {m : OIT.Model} {E : m.D → Prop} {H : Bool → m.D → m.D → Prop}
    (s : m.D → m.D) (hi : ∀ x, s (s x) = x) (he : ∀ x, E x ↔ E (s x))
    (hj : JointInvariant s H) : Symmetry m E H s := by
  refine ⟨?_,fun x => ⟨s x,hi x⟩,he,hj⟩
  intro x y h
  exact (hi x).symm.trans ((congrArg s h).trans (hi y))

theorem sym_profile {m : OIT.Model} {E : m.D → Prop} {H : Bool → m.D → m.D → Prop}
    {s : m.D → m.D} (hs : Symmetry m E H s) (x : m.D) :
    profile m E x = profile m E (s x) := by
  classical
  by_cases hx : E x
  · exact (profile_of_esse m E x hx).trans (profile_of_esse m E (s x) ((hs.preservesE x).1 hx)).symm
  · exact (profile_of_receiver m E x hx).trans
      (profile_of_receiver m E (s x) (fun h => hx ((hs.preservesE x).2 h))).symm

-- Unary sections of the qualitative profile; binary dependence and the
-- two labelled witness relations. Equality belongs to SFormula itself.
noncomputable def unary (m : OIT.Model) (E : m.D → Prop) : (Bool → Prop) → m.D → Prop :=
  Pullback (profile m E)

def binary (m : OIT.Model) (H : Bool → m.D → m.D → Prop) : Option Bool → m.D → m.D → Prop
  | none => m.R
  | some b => H b

theorem sym_binary (m : OIT.Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop)
    (hc : Common m E) (s : m.D → m.D) (hs : Symmetry m E H s) :
    ∀ b x y, binary m H b x y ↔ binary m H b (s x) (s y) := by
  intro b x y
  cases b with
  | none =>
    change m.R x y ↔ m.R (s x) (s y)
    exact (hc.edge x y).trans ((and_congr (hs.preservesE x) (not_congr (hs.preservesE y))).trans
      (hc.edge (s x) (s y)).symm)
  | some g => exact hs.joint g x y

theorem orbit_indiscernible (m : OIT.Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop)
    (hc : Common m E) (ho : Orbit m E H) (x y : m.D) (hx : E x) (hy : E y)
    (f : SFormula (Bool → Prop) (Option Bool)) (hf : Scoped 1 f)
    (ρ σ : Nat → m.D) (hr : ρ 0 = x) (ht : σ 0 = y) :
    SEval (unary m E) (binary m H) ρ f ↔ SEval (unary m E) (binary m H) σ f := by
  obtain ⟨s,hs,hxy⟩ := ho x y hx hy
  have hu : ∀ u z, unary m E u z ↔ unary m E u (s z) := by
    intro u z
    exact PropertyCompletenessAudit.pullback_invariant (profile m E) u z (s z) (sym_profile hs z)
  have h0 : σ 0 = s (ρ 0) := by
    rw [hr,ht,hxy]
  exact StructuralIndiscernibilityAudit.unary_orbit_indiscernible (unary m E) (binary m H) s
    hs.injective hs.surjective hu (sym_binary m E H hc s hs) f hf ρ σ h0

structure Base (m : OIT.Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop) : Prop where
  phase1 : UnifiedBase m E
  existsE : ∃ x, E x
  equalProfiles : EqualProfiles E (profile m E)
  respects : ProfileRespects E (profile m E)
  boolean : BooleanClosed (unary m E)
  extensional : Extensional (unary m E)
  complete : InvariantComplete (unary m E) (fun x y => profile m E x = profile m E y)
  objectNoRegress : ¬ Extension.HasRegress m
  factNoRegress : ¬ Extension.HasRegress facts
  sound : GroundSound E H
  total : GroundTotal E H
  symmetric : ∀ g x y, H g x y ↔ H g y x
  factSound : GroundSound E (factLift H)
  demand : IdentityGroundingAudit.IdentityDemand facts E token (factLift H)
  orbit : Orbit m E H
  indiscernible : ∀ x y, E x → E y → ∀ (f : SFormula (Bool → Prop) (Option Bool)), Scoped 1 f →
    ∀ (ρ σ : Nat → m.D), ρ 0 = x → σ 0 = y →
      (SEval (unary m E) (binary m H) ρ f ↔ SEval (unary m E) (binary m H) σ f)

theorem build (m : OIT.Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop)
    (hc : Common m E) (hs : GroundSound E H) (ht : GroundTotal E H)
    (hy : ∀ g x y, H g x y ↔ H g y x) (ho : Orbit m E H) : Base m E H := by
  obtain ⟨hb,he,hq⟩ := qualitative_complete m E hc
  exact ⟨common_unified m E hc,exists_esse m E hc,profiles_equal m E,profile_respects m E,
    hb,he,hq,common_no_regress m E hc,facts_no_regress,hs,ht,hy,fact_sound E H hs,
    fact_demand E H ht,ho,orbit_indiscernible m E H hc ho⟩

def simpleWitness {X : Type} (E : X → Prop) (g : Bool) (x y : X) : Prop :=
  g = false ∧ E x ∧ E y ∧ x ≠ y

theorem simple_sound {X : Type} (E : X → Prop) : GroundSound E (simpleWitness E) :=
  fun _ _ _ h => h.2

theorem simple_total {X : Type} (E : X → Prop) : GroundTotal E (simpleWitness E) :=
  fun _ _ hx hy hn => ⟨false,rfl,hx,hy,hn⟩

theorem simple_symmetric {X : Type} (E : X → Prop) (g : Bool) (x y : X) :
    simpleWitness E g x y ↔ simpleWitness E g y x := by
  exact ⟨fun h => ⟨h.1,h.2.2.1,h.2.1,Ne.symm h.2.2.2⟩,
    fun h => ⟨h.1,h.2.2.1,h.2.1,Ne.symm h.2.2.2⟩⟩

theorem simple_joint {X : Type} (E : X → Prop) (s : X → X) (hi : Function.Injective s)
    (he : ∀ x, E x ↔ E (s x)) : JointInvariant s (simpleWitness E) := by
  intro g x y
  constructor
  · intro h
    exact ⟨h.1,(he x).1 h.2.1,(he y).1 h.2.2.1,fun e => h.2.2.2 (hi e)⟩
  · intro h
    exact ⟨h.1,(he x).2 h.2.1,(he y).2 h.2.2.1,fun e => h.2.2.2 (congrArg s e)⟩

theorem star_orbit : Orbit star starEsse (simpleWitness starEsse) := by
  intro x y hx hy
  have hx' : x = (0 : Fin 3) := hx
  have hy' : y = (0 : Fin 3) := hy
  exact ⟨id,sym_id star starEsse _,hx'.trans hy'.symm⟩

theorem twin_swap_sym : Symmetry twin twinEsse (simpleWitness twinEsse) swapRoot := by
  have he : ∀ x : Fin 3, twinEsse x ↔ twinEsse (swapRoot x) := fun x =>
    (StructuralIndiscernibilityAudit.swap_ne_two x).symm
  have hi : Function.Injective swapRoot := by
    intro x y h
    exact (StructuralIndiscernibilityAudit.swap_involutive x).symm.trans
      ((congrArg swapRoot h).trans (StructuralIndiscernibilityAudit.swap_involutive y))
  exact sym_invol (m := twin) (E := twinEsse) (H := simpleWitness twinEsse)
    swapRoot StructuralIndiscernibilityAudit.swap_involutive he (simple_joint twinEsse swapRoot hi he)

theorem twin_orbit : Orbit twin twinEsse (simpleWitness twinEsse) := by
  classical
  intro x y hx hy
  by_cases he : x = y
  · exact ⟨id,sym_id twin twinEsse _,he⟩
  · refine ⟨swapRoot,twin_swap_sym,?_⟩
    rcases IdentityGroundingAudit.twin_pair_cases x y hx hy he with h | h
    · rw [h.1,h.2] <;> decide
    · rw [h.1,h.2] <;> decide

theorem star_base : Base star starEsse (simpleWitness starEsse) :=
  build star starEsse _ UnifiedMetaphysicsAudit.star_common (simple_sound _) (simple_total _)
    (simple_symmetric _) star_orbit

theorem twin_base : Base twin twinEsse (simpleWitness twinEsse) :=
  build twin twinEsse _ UnifiedMetaphysicsAudit.twin_common (simple_sound _) (simple_total _)
    (simple_symmetric _) twin_orbit

theorem unified_uniqueness_independent :
    (∃ (m : OIT.Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop), Base m E H ∧ ExactlyOne m E) ∧
    (∃ (m : OIT.Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop), Base m E H ∧ ¬ ExactlyOne m E) :=
  ⟨⟨star,starEsse,_,star_base,ThomisticAudit.star_unique⟩,
    ⟨twin,twinEsse,_,twin_base,ThomisticAudit.twin_not_unique⟩⟩

-- Profile substitution, unlike joint symmetry, excludes every real pair.
theorem profile_invariance_iff_unique (m : OIT.Model) (E : m.D → Prop)
    (H : Bool → m.D → m.D → Prop) (h : Base m E H) :
    ProfileInvariant (profile m E) H ↔ ExactlyOne m E := by
  constructor
  · intro hi
    obtain ⟨a,ha⟩ := h.existsE
    refine ⟨a,ha,?_⟩
    intro y hy
    exact GroundingAdequacyAudit.adequate_total_implies_injective E (profile m E) H h.sound hi h.total
      y a hy ha (h.equalProfiles y a hy ha)
  · rintro ⟨a,ha,hu⟩ g x x' y y' hx hy
    have hn : ∀ g x y, ¬ H g x y := by
      intro g x y hg
      obtain ⟨hx,hy,hd⟩ := h.sound g x y hg
      exact hd ((hu x hx).trans (hu y hy).symm)
    exact ⟨fun hg => (hn g x y hg).elim,fun hg => (hn g x' y' hg).elim⟩

-- Closing the explanation demand under distinction facts alone is another
-- sufficient bridge. Without closure the fact graph has terminal grounds.
theorem closed_demand_iff_unique (m : OIT.Model) (E : m.D → Prop)
    (H : Bool → m.D → m.D → Prop) (h : Base m E H) :
    IndividuationAudit.ClosedDemand facts (IdentityGroundingAudit.DifferenceFacts facts E token) ↔ ExactlyOne m E := by
  classical
  constructor
  · intro hc
    obtain ⟨a,ha⟩ := h.existsE
    refine ⟨a,ha,?_⟩
    intro y hy
    by_contra hn
    exact h.factNoRegress (IndividuationAudit.closed_demand_regress facts _ hc
      ⟨(2 : Fin 3),y,a,hy,ha,hn,rfl⟩)
  · rintro ⟨a,ha,hu⟩ d hd
    obtain ⟨x,y,hx,hy,hn,_⟩ := hd
    exact (hn ((hu x hx).trans (hu y hy).symm)).elim

theorem twin_ground_nonvacuous : ∃ x y : twin.D, twinEsse x ∧ twinEsse y ∧ x ≠ y ∧
    factLift (simpleWitness twinEsse) (0 : Fin 3) x y ∧ facts.R (0 : Fin 3) (token x y) := by
  have h0 : (0 : Fin 3) ≠ 2 := by decide
  have h1 : (1 : Fin 3) ≠ 2 := by decide
  have hn : (0 : Fin 3) ≠ 1 := by decide
  exact ⟨(0 : Fin 3),(1 : Fin 3),h0,h1,hn,
    Or.inl ⟨rfl,rfl,h0,h1,hn⟩,⟨h0,rfl⟩⟩

-- Integrate the actual previous four-root implicit-definability example.
theorem grid_common : Common gridModel gridEsse := by
  apply common_of_old gridModel gridEsse ImplicitDefinabilityAudit.grid_esse_base
  · intro x; exact True.intro
  · intro x y
    change (x ≠ none ∧ y = none) ↔ (x ≠ none ∧ ¬ y ≠ none)
    exact and_congr Iff.rfl not_not.symm
  · exact ⟨none,fun h => h rfl⟩

def gridMove (s : Grid → Grid) : GridDomain → GridDomain := Option.map s

theorem grid_sym (G : Bool → Grid → Grid → Prop) (s : Grid → Grid)
    (hi : ∀ x, s (s x) = x) (hj : JointInvariant s G) :
    Symmetry gridModel gridEsse (liftGround G) (gridMove s) := by
  refine sym_invol (m := gridModel) (E := gridEsse) (H := liftGround G) (gridMove s) ?_ ?_ ?_
  · intro x; cases x with
    | none => rfl
    | some a => exact congrArg some (hi a)
  · intro x; cases x <;> simp [gridEsse,gridMove]
  · intro g x y
    cases x with
    | none => cases y <;> exact Iff.rfl
    | some a =>
      cases y with
      | none => exact Iff.rfl
      | some b => exact hj g a b

theorem grid_orbit (G : Bool → Grid → Grid → Prop)
    (h1 : JointInvariant flipFirst G) (h2 : JointInvariant flipSecond G) :
    Orbit gridModel gridEsse (liftGround G) := by
  intro x y hx hy
  cases x with
  | none => exact (hx rfl).elim
  | some a =>
    cases y with
    | none => exact (hy rfl).elim
    | some b =>
      have s1 := grid_sym G flipFirst RelationalGroundingAudit.flip_first_involutive h1
      have s2 := grid_sym G flipSecond RelationalGroundingAudit.flip_second_involutive h2
      have s0 := sym_id gridModel gridEsse (liftGround G)
      have s12 := sym_comp s1 s2
      rcases a with ⟨a1,a2⟩
      rcases b with ⟨b1,b2⟩
      cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;>
        first | exact ⟨id,s0,rfl⟩ | exact ⟨gridMove flipFirst,s1,rfl⟩ |
          exact ⟨gridMove flipSecond,s2,rfl⟩ |
          exact ⟨fun x => gridMove flipSecond (gridMove flipFirst x),s12,rfl⟩

theorem grid_base (G : Bool → Grid → Grid → Prop) (h : ImplicitDefinabilityAudit.Admissible G) :
    Base gridModel gridEsse (liftGround G) := by
  apply build gridModel gridEsse (liftGround G) grid_common
    (ImplicitDefinabilityAudit.lift_sound G h.1) (ImplicitDefinabilityAudit.lift_total G h.2.1)
  · intro g x y
    cases x with
    | none => cases y <;> exact Iff.rfl
    | some a =>
      cases y with
      | none => exact Iff.rfl
      | some b => exact h.2.2.2.2.1 g a b
  · exact grid_orbit G h.2.2.1 h.2.2.2.1

theorem grid_split_base : Base gridModel gridEsse (liftGround splitGround) :=
  grid_base splitGround ImplicitDefinabilityAudit.split_admissible

theorem grid_overlap_base : Base gridModel gridEsse (liftGround overlapGround) :=
  grid_base overlapGround ImplicitDefinabilityAudit.overlap_admissible

def RichGridExpansion (H : Bool → GridDomain → GridDomain → Prop) : Prop :=
  Base gridModel gridEsse H ∧ OITExpansion H

theorem grid_split_rich : RichGridExpansion (liftGround splitGround) :=
  ⟨grid_split_base,ImplicitDefinabilityAudit.lift_admissible splitGround ImplicitDefinabilityAudit.split_admissible⟩

theorem grid_overlap_rich : RichGridExpansion (liftGround overlapGround) :=
  ⟨grid_overlap_base,ImplicitDefinabilityAudit.lift_admissible overlapGround ImplicitDefinabilityAudit.overlap_admissible⟩

theorem unified_not_implicitly_unique : ¬ ImplicitUnique RichGridExpansion := by
  intro h
  have he := h (liftGround splitGround) (liftGround overlapGround) grid_split_rich grid_overlap_rich
  obtain ⟨x,y,hf,ht⟩ := ImplicitDefinabilityAudit.overlap_has_overlap
  exact ImplicitDefinabilityAudit.split_no_overlap ⟨x,y,(he false (some x) (some y)).mpr hf,
    (he true (some x) (some y)).mpr ht⟩

theorem grid_not_unique : ¬ ExactlyOne gridModel gridEsse := by
  rintro ⟨a,ha,hu⟩
  have h0 : gridEsse (some (false,false)) := by simp [gridEsse]
  have h1 : gridEsse (some (true,false)) := by simp [gridEsse]
  have he := (hu _ h0).trans (hu _ h1).symm
  have hbad : (false : Bool) = true := congrArg Prod.fst (Option.some.inj he)
  cases hbad

theorem rich_fixed_reduct_gap :
    RichGridExpansion (liftGround splitGround) ∧ RichGridExpansion (liftGround overlapGround) ∧
    ¬ ExactlyOne gridModel gridEsse ∧ ¬ ImplicitUnique RichGridExpansion :=
  ⟨grid_split_rich,grid_overlap_rich,grid_not_unique,unified_not_implicitly_unique⟩

end OIT.UnifiedMetaphysicsPhase2

#print axioms OIT.UnifiedMetaphysicsPhase2.profile_of_esse
#print axioms OIT.UnifiedMetaphysicsPhase2.profile_of_receiver
#print axioms OIT.UnifiedMetaphysicsPhase2.profiles_equal
#print axioms OIT.UnifiedMetaphysicsPhase2.profile_respects
#print axioms OIT.UnifiedMetaphysicsPhase2.qualitative_complete
#print axioms OIT.UnifiedMetaphysicsPhase2.common_no_regress
#print axioms OIT.UnifiedMetaphysicsPhase2.fact_sound
#print axioms OIT.UnifiedMetaphysicsPhase2.fact_demand
#print axioms OIT.UnifiedMetaphysicsPhase2.facts_no_regress
#print axioms OIT.UnifiedMetaphysicsPhase2.sym_id
#print axioms OIT.UnifiedMetaphysicsPhase2.sym_comp
#print axioms OIT.UnifiedMetaphysicsPhase2.sym_invol
#print axioms OIT.UnifiedMetaphysicsPhase2.sym_profile
#print axioms OIT.UnifiedMetaphysicsPhase2.sym_binary
#print axioms OIT.UnifiedMetaphysicsPhase2.orbit_indiscernible
#print axioms OIT.UnifiedMetaphysicsPhase2.build
#print axioms OIT.UnifiedMetaphysicsPhase2.simple_sound
#print axioms OIT.UnifiedMetaphysicsPhase2.simple_total
#print axioms OIT.UnifiedMetaphysicsPhase2.simple_symmetric
#print axioms OIT.UnifiedMetaphysicsPhase2.simple_joint
#print axioms OIT.UnifiedMetaphysicsPhase2.star_orbit
#print axioms OIT.UnifiedMetaphysicsPhase2.twin_swap_sym
#print axioms OIT.UnifiedMetaphysicsPhase2.twin_orbit
#print axioms OIT.UnifiedMetaphysicsPhase2.star_base
#print axioms OIT.UnifiedMetaphysicsPhase2.twin_base
#print axioms OIT.UnifiedMetaphysicsPhase2.unified_uniqueness_independent
#print axioms OIT.UnifiedMetaphysicsPhase2.profile_invariance_iff_unique
#print axioms OIT.UnifiedMetaphysicsPhase2.closed_demand_iff_unique
#print axioms OIT.UnifiedMetaphysicsPhase2.twin_ground_nonvacuous
#print axioms OIT.UnifiedMetaphysicsPhase2.grid_common
#print axioms OIT.UnifiedMetaphysicsPhase2.grid_sym
#print axioms OIT.UnifiedMetaphysicsPhase2.grid_orbit
#print axioms OIT.UnifiedMetaphysicsPhase2.grid_base
#print axioms OIT.UnifiedMetaphysicsPhase2.grid_split_base
#print axioms OIT.UnifiedMetaphysicsPhase2.grid_overlap_base
#print axioms OIT.UnifiedMetaphysicsPhase2.grid_split_rich
#print axioms OIT.UnifiedMetaphysicsPhase2.grid_overlap_rich
#print axioms OIT.UnifiedMetaphysicsPhase2.unified_not_implicitly_unique
#print axioms OIT.UnifiedMetaphysicsPhase2.grid_not_unique
#print axioms OIT.UnifiedMetaphysicsPhase2.rich_fixed_reduct_gap
#eval Lean.versionString


/-! Phase III: cardinal freedom of the EXACT Phase II base.
    Every inhabited small type is realized as the type of esse roots.
    The common receiver is represented by none, and no new uniqueness
    assumption is added. Cardinality and symmetry are metatheoretic. -/
namespace OIT.UnifiedMetaphysicsPhase3
open OIT
open OIT.SimplicityTest (Root)
open OIT.ThomisticAudit (EsseBase ExactlyOne)
open OIT.UnifiedMetaphysicsAudit (Common common_of_old)
open OIT.UnifiedMetaphysicsPhase2 (Base Orbit Symmetry simpleWitness simple_sound simple_total simple_symmetric simple_joint sym_invol build)

abbrev family (X : Type) : OIT.Model where
  D := Option X
  R := fun x y => x ≠ none ∧ y = none
  sphere := fun _ => True
  marker := fun y => y = none

def esse {X : Type} (x : Option X) : Prop := x ≠ none

def witness (X : Type) : Bool → Option X → Option X → Prop :=
  simpleWitness (@esse X)

theorem some_esse {X : Type} (x : X) : esse (some x) := by
  intro h
  cases h

theorem none_not_esse (X : Type) : ¬ @esse X none := fun h => h rfl

theorem family_basis (X : Type) (a : X) : Basis (family X) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro x h; exact h.1 h.2
  · intro x y z hxy hyz; exact (hyz.1 hxy.2).elim
  · intro x y h; exact ⟨True.intro,True.intro⟩
  · exact ⟨some a,True.intro⟩
  · exact ⟨none,rfl⟩
  · intro x hx; exact ⟨some a,some_esse a,hx⟩

theorem family_root (X : Type) (a : X) (x : Option X) :
    Root (family X) x ↔ esse x := by
  constructor
  · intro h he; exact h.2 ⟨some a,some_esse a,he⟩
  · intro h; exact ⟨True.intro,fun ⟨y,hy⟩ => h hy.2⟩

theorem family_coverage (X : Type) (a : X) : BridgeOmega (family X) := by
  classical
  intro x hx
  by_cases he : x = none
  · exact ⟨some a,True.intro,((family_root X a (some a)).mpr (some_esse a)).2,
      Or.inr ⟨some_esse a,he⟩⟩
  · exact ⟨x,True.intro,((family_root X a x).mpr he).2,Or.inl rfl⟩

theorem family_old (X : Type) (a : X) :
    EsseBase (family X) (@esse X) (fun _ => False) (fun _ _ => False)
      (fun _ _ => False) (fun _ _ => False) (fun _ _ => False) := by
  refine ⟨family_basis X a,family_coverage X a,?_,⟨some a,some_esse a⟩,?_,?_,?_⟩
  · exact ⟨fun x h => h,fun x y z h _ => h.elim⟩
  · intro x; exact (family_root X a x).symm
  · intro x hx; exact ⟨fun ⟨y,hy⟩ => hy,fun h => h⟩
  · intro x y hx hy; exact ⟨fun h => h,fun h => h,fun h => h⟩

theorem family_common (X : Type) (a : X) : Common (family X) (@esse X) := by
  classical
  apply common_of_old (family X) (@esse X) (family_old X a)
  · intro x; exact True.intro
  · intro x y
    change (x ≠ none ∧ y = none) ↔ (x ≠ none ∧ ¬ y ≠ none)
    exact and_congr Iff.rfl not_not.symm
  · exact ⟨none,none_not_esse X⟩

-- A transposition of any two elements; no finite enumeration of X needed.
noncomputable def exchange {X : Type} (a b x : X) : X := by
  classical
  exact if x = a then b else if x = b then a else x

theorem exchange_left {X : Type} (a b : X) : exchange a b a = b := by
  classical
  simp [exchange]

theorem exchange_involutive {X : Type} (a b x : X) :
    exchange a b (exchange a b x) = x := by
  classical
  by_cases hab : a = b
  · subst b
    by_cases hx : x = a
    · subst x; simp [exchange]
    · simp [exchange,hx]
  · by_cases ha : x = a
    · subst x; simp [exchange,hab,Ne.symm hab]
    · by_cases hb : x = b
      · subst x; simp [exchange,hab,Ne.symm hab]
      · simp [exchange,ha,hb]

noncomputable def move {X : Type} (a b : X) : Option X → Option X :=
  Option.map (exchange a b)

theorem move_involutive {X : Type} (a b : X) (x : Option X) :
    move a b (move a b x) = x := by
  cases x with
  | none => rfl
  | some z => exact congrArg some (exchange_involutive a b z)

theorem move_injective {X : Type} (a b : X) : Function.Injective (move a b) := by
  intro x y h
  exact (move_involutive a b x).symm.trans ((congrArg (move a b) h).trans (move_involutive a b y))

theorem move_preserves_esse {X : Type} (a b : X) (x : Option X) :
    esse x ↔ esse (move a b x) := by
  cases x with
  | none => exact Iff.rfl
  | some z => exact ⟨fun _ => some_esse (exchange a b z),fun _ => some_esse z⟩

theorem move_symmetry (X : Type) (a b : X) :
    Symmetry (family X) (@esse X) (witness X) (move a b) := by
  exact sym_invol (m := family X) (E := @esse X) (H := witness X)
    (move a b) (move_involutive a b) (move_preserves_esse a b)
    (simple_joint (@esse X) (move a b) (move_injective a b) (move_preserves_esse a b))

theorem family_orbit (X : Type) : Orbit (family X) (@esse X) (witness X) := by
  intro x y hx hy
  cases x with
  | none => exact (hx rfl).elim
  | some a =>
    cases y with
    | none => exact (hy rfl).elim
    | some b =>
      refine ⟨move a b,move_symmetry X a b,?_⟩
      exact congrArg some (exchange_left a b)

theorem family_base (X : Type) (a : X) : Base (family X) (@esse X) (witness X) :=
  build (family X) (@esse X) (witness X) (family_common X a)
    (simple_sound (@esse X)) (simple_total (@esse X))
    (simple_symmetric (@esse X)) (family_orbit X)

-- The receiver is not merely a formal marker: every root grounds it.
theorem all_roots_ground_receiver (X : Type) (x : X) :
    (family X).R (some x) none := ⟨some_esse x,rfl⟩

theorem no_root_grounds_root (X : Type) (x y : X) :
    ¬ (family X).R (some x) (some y) := fun h => some_esse y h.2

theorem distinct_roots_have_witness (X : Type) (x y : X) (h : x ≠ y) :
    witness X false (some x) (some y) :=
  ⟨rfl,some_esse x,some_esse y,fun he => h (Option.some.inj he)⟩

def rootMap (X : Type) (x : X) : {z : (family X).D // esse z} := ⟨some x,some_esse x⟩

theorem rootMap_injective (X : Type) : Function.Injective (rootMap X) := by
  intro x y h
  exact Option.some.inj (congrArg Subtype.val h)

theorem rootMap_surjective (X : Type) : Function.Surjective (rootMap X) := by
  rintro ⟨z,hz⟩
  cases z with
  | none => exact (hz rfl).elim
  | some x => exact ⟨x,Subtype.ext rfl⟩

noncomputable def rootEquiv (X : Type) : X ≃ {z : (family X).D // esse z} :=
  Equiv.ofBijective (rootMap X) ⟨rootMap_injective X,rootMap_surjective X⟩

-- Every inhabited type, not just a finite list of examples, occurs.
theorem arbitrary_root_type (X : Type) (h : Nonempty X) :
    ∃ (m : OIT.Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      Base m E H ∧ Nonempty (X ≃ {x : m.D // E x}) := by
  obtain ⟨a⟩ := h
  exact ⟨family X,@esse X,witness X,family_base X a,⟨rootEquiv X⟩⟩

-- Exact finite cardinalities are witnessed by actual bijections.
theorem every_positive_finite_cardinality (n : Nat) (hn : 0 < n) :
    ∃ (m : OIT.Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      Base m E H ∧ Nonempty (Fin n ≃ {x : m.D // E x}) :=
  arbitrary_root_type (Fin n) ⟨⟨0,hn⟩⟩

theorem every_positive_finite_count (n : Nat) (hn : 0 < n) :
    ∃ (m : OIT.Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      Base m E H ∧ Nat.card {x : m.D // E x} = n := by
  obtain ⟨m,E,H,hb,⟨e⟩⟩ := every_positive_finite_cardinality n hn
  refine ⟨m,E,H,hb,?_⟩
  calc
    Nat.card {x : m.D // E x} = Nat.card (Fin n) := Nat.card_congr e.symm
    _ = n := by simp

theorem countably_infinite_cardinality :
    ∃ (m : OIT.Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      Base m E H ∧ Nonempty (Nat ≃ {x : m.D // E x}) :=
  arbitrary_root_type Nat ⟨0⟩

theorem infinite_family_roots : Infinite {x : (family Nat).D // esse x} :=
  Infinite.of_injective (rootMap Nat) (rootMap_injective Nat)

theorem infinite_model :
    ∃ (m : OIT.Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      Base m E H ∧ Infinite {x : m.D // E x} :=
  ⟨family Nat,@esse Nat,witness Nat,family_base Nat 0,infinite_family_roots⟩

-- A first-order cardinal bound of at most n roots excludes an injective
-- list of n+1 roots. One countable model refutes ALL such finite bounds.
def AtMostN (m : OIT.Model) (E : m.D → Prop) (n : Nat) : Prop :=
  ∀ f : Fin (n + 1) → m.D, (∀ i, E (f i)) → ¬ Function.Injective f

theorem countable_refutes_bound (n : Nat) : ¬ AtMostN (family Nat) (@esse Nat) n := by
  intro h
  let f : Fin (n + 1) → (family Nat).D := fun i => some i.val
  apply h f (fun i => some_esse i.val)
  intro i j he
  exact Fin.ext (Option.some.inj he)

theorem one_model_refutes_all_finite_bounds :
    ∃ (m : OIT.Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      Base m E H ∧ ∀ n : Nat, ¬ AtMostN m E n :=
  ⟨family Nat,@esse Nat,witness Nat,family_base Nat 0,countable_refutes_bound⟩

-- Cardinal freedom does not mean zero roots are admitted.
theorem zero_roots_excluded (m : OIT.Model) (E : m.D → Prop)
    (H : Bool → m.D → m.D → Prop) (h : Base m E H) : ¬ (∀ x, ¬ E x) := by
  intro hn
  obtain ⟨x,hx⟩ := h.existsE
  exact hn x hx

theorem family_unique_iff (X : Type) :
    ExactlyOne (family X) (@esse X) ↔ ∃ a : X, ∀ b : X, b = a := by
  constructor
  · rintro ⟨z,hz,hu⟩
    cases z with
    | none => exact (hz rfl).elim
    | some a => exact ⟨a,fun b => Option.some.inj (hu (some b) (some_esse b))⟩
  · rintro ⟨a,ha⟩
    refine ⟨some a,some_esse a,?_⟩
    intro z hz
    cases z with
    | none => exact (hz rfl).elim
    | some b => exact congrArg some (ha b)

-- Any model of Phase II with an E is compatible with this construction's
-- full cardinal spectrum only at the level of the class, not per model.
end OIT.UnifiedMetaphysicsPhase3

#print axioms OIT.UnifiedMetaphysicsPhase3.some_esse
#print axioms OIT.UnifiedMetaphysicsPhase3.none_not_esse
#print axioms OIT.UnifiedMetaphysicsPhase3.family_basis
#print axioms OIT.UnifiedMetaphysicsPhase3.family_root
#print axioms OIT.UnifiedMetaphysicsPhase3.family_coverage
#print axioms OIT.UnifiedMetaphysicsPhase3.family_old
#print axioms OIT.UnifiedMetaphysicsPhase3.family_common
#print axioms OIT.UnifiedMetaphysicsPhase3.exchange_left
#print axioms OIT.UnifiedMetaphysicsPhase3.exchange_involutive
#print axioms OIT.UnifiedMetaphysicsPhase3.move_involutive
#print axioms OIT.UnifiedMetaphysicsPhase3.move_injective
#print axioms OIT.UnifiedMetaphysicsPhase3.move_preserves_esse
#print axioms OIT.UnifiedMetaphysicsPhase3.move_symmetry
#print axioms OIT.UnifiedMetaphysicsPhase3.family_orbit
#print axioms OIT.UnifiedMetaphysicsPhase3.family_base
#print axioms OIT.UnifiedMetaphysicsPhase3.all_roots_ground_receiver
#print axioms OIT.UnifiedMetaphysicsPhase3.no_root_grounds_root
#print axioms OIT.UnifiedMetaphysicsPhase3.distinct_roots_have_witness
#print axioms OIT.UnifiedMetaphysicsPhase3.rootMap_injective
#print axioms OIT.UnifiedMetaphysicsPhase3.rootMap_surjective
#print axioms OIT.UnifiedMetaphysicsPhase3.arbitrary_root_type
#print axioms OIT.UnifiedMetaphysicsPhase3.every_positive_finite_cardinality
#print axioms OIT.UnifiedMetaphysicsPhase3.every_positive_finite_count
#print axioms OIT.UnifiedMetaphysicsPhase3.countably_infinite_cardinality
#print axioms OIT.UnifiedMetaphysicsPhase3.infinite_family_roots
#print axioms OIT.UnifiedMetaphysicsPhase3.infinite_model
#print axioms OIT.UnifiedMetaphysicsPhase3.countable_refutes_bound
#print axioms OIT.UnifiedMetaphysicsPhase3.one_model_refutes_all_finite_bounds
#print axioms OIT.UnifiedMetaphysicsPhase3.zero_roots_excluded
#print axioms OIT.UnifiedMetaphysicsPhase3.family_unique_iff
#print axioms OIT.UnifiedMetaphysicsPhase3.rootEquiv
#eval Lean.versionString

/-! Phase IV: relational freedom of the EXACT Phase II base.
    Undirected vertex-transitive graphs are encoded by a pair of labelled
    distinction-witness relations. The underlying ontological dependence
    is unchanged; these are not additional dependence edges. -/
namespace OIT.UnifiedMetaphysicsPhase4
open OIT
open OIT.UnifiedMetaphysicsPhase2 (Base Orbit Symmetry build)
open OIT.UnifiedMetaphysicsPhase3 (family esse some_esse family_common exchange exchange_left exchange_involutive rootEquiv)
open OIT.GroundingAdequacyAudit (GroundSound GroundTotal)
open OIT.RelationalGroundingAudit (JointInvariant)

-- Q can be any symmetric covering pair of relations, on distinct roots.
def Lift {X : Type} (Q : Bool → X → X → Prop) (g : Bool) : Option X → Option X → Prop
  | some x, some y => x ≠ y ∧ Q g x y
  | _, _ => False

def Cover {X : Type} (Q : Bool → X → X → Prop) : Prop :=
  ∀ x y, x ≠ y → ∃ g, Q g x y

def SymmetricLabels {X : Type} (Q : Bool → X → X → Prop) : Prop :=
  ∀ g x y, Q g x y ↔ Q g y x

def TransitiveAction {X : Type} (Q : Bool → X → X → Prop) : Prop :=
  ∀ a b : X, ∃ s : X → X, Function.Bijective s ∧ JointInvariant s Q ∧ s a = b

theorem lift_sound {X : Type} (Q : Bool → X → X → Prop) :
    GroundSound (@esse X) (Lift Q) := by
  intro g x y h
  cases x with
  | none => exact h.elim
  | some a =>
    cases y with
    | none => exact h.elim
    | some b =>
      exact ⟨some_esse a,some_esse b,fun e => h.1 (Option.some.inj e)⟩

theorem lift_total {X : Type} (Q : Bool → X → X → Prop) (hc : Cover Q) :
    GroundTotal (@esse X) (Lift Q) := by
  intro x y hx hy hne
  cases x with
  | none => exact (hx rfl).elim
  | some a =>
    cases y with
    | none => exact (hy rfl).elim
    | some b =>
      have hab : a ≠ b := fun e => hne (congrArg some e)
      obtain ⟨g,hg⟩ := hc a b hab
      exact ⟨g,hab,hg⟩

theorem lift_symmetric {X : Type} (Q : Bool → X → X → Prop) (hs : SymmetricLabels Q) :
    ∀ g x y, Lift Q g x y ↔ Lift Q g y x := by
  intro g x y
  cases x <;> cases y
  · exact Iff.rfl
  · exact Iff.rfl
  · exact Iff.rfl
  · exact and_congr ⟨Ne.symm,Ne.symm⟩ (hs g _ _)

theorem lift_symmetry {X : Type} (Q : Bool → X → X → Prop) (s : X → X)
    (hb : Function.Bijective s) (hj : JointInvariant s Q) :
    Symmetry (family X) (@esse X) (Lift Q) (Option.map s) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro x y h
    cases x with
    | none => cases y <;> cases h <;> rfl
    | some a =>
      cases y with
      | none => cases h
      | some b => exact congrArg some (hb.1 (Option.some.inj h))
  · intro y
    cases y with
    | none => exact ⟨none,rfl⟩
    | some b =>
      obtain ⟨a,ha⟩ := hb.2 b
      exact ⟨some a,congrArg some ha⟩
  · intro x
    cases x with
    | none => exact Iff.rfl
    | some a => exact ⟨fun _ => some_esse (s a),fun _ => some_esse a⟩
  · intro g x y
    cases x <;> cases y
    · exact Iff.rfl
    · exact Iff.rfl
    · exact Iff.rfl
    · exact and_congr ⟨fun h e => h (hb.1 e),fun h e => h (congrArg s e)⟩ (hj g _ _)

theorem lift_orbit {X : Type} (Q : Bool → X → X → Prop) (ht : TransitiveAction Q) :
    Orbit (family X) (@esse X) (Lift Q) := by
  intro x y hx hy
  cases x with
  | none => exact (hx rfl).elim
  | some a =>
    cases y with
    | none => exact (hy rfl).elim
    | some b =>
      obtain ⟨s,hb,hj,he⟩ := ht a b
      exact ⟨Option.map s,lift_symmetry Q s hb hj,congrArg some he⟩

theorem lift_base {X : Type} (a : X) (Q : Bool → X → X → Prop)
    (hc : Cover Q) (hs : SymmetricLabels Q) (ht : TransitiveAction Q) :
    Base (family X) (@esse X) (Lift Q) :=
  build (family X) (@esse X) (Lift Q) (family_common X a)
    (lift_sound Q) (lift_total Q hc) (lift_symmetric Q hs) (lift_orbit Q ht)

-- Any undirected vertex-transitive graph gives an admissible expansion.
-- The complement label is applied only to distinct roots by Lift.
def GraphLabels {X : Type} (P : X → X → Prop) (g : Bool) (x y : X) : Prop :=
  if g then ¬ P x y else P x y

theorem graph_cover {X : Type} (P : X → X → Prop) : Cover (GraphLabels P) := by
  classical
  intro x y _
  by_cases hp : P x y
  · exact ⟨false,by simpa [GraphLabels] using hp⟩
  · exact ⟨true,by simpa [GraphLabels] using hp⟩

theorem graph_symmetric {X : Type} (P : X → X → Prop)
    (hs : ∀ x y, P x y ↔ P y x) : SymmetricLabels (GraphLabels P) := by
  intro g x y
  cases g
  · exact hs x y
  · exact not_congr (hs x y)

theorem graph_action {X : Type} (P : X → X → Prop)
    (ht : ∀ a b : X, ∃ s : X → X, Function.Bijective s ∧
      (∀ x y, P x y ↔ P (s x) (s y)) ∧ s a = b) : TransitiveAction (GraphLabels P) := by
  intro a b
  obtain ⟨s,hb,hp,he⟩ := ht a b
  refine ⟨s,hb,?_,he⟩
  intro g x y
  cases g
  · exact hp x y
  · exact not_congr (hp x y)

theorem graph_base {X : Type} (a : X) (P : X → X → Prop)
    (hs : ∀ x y, P x y ↔ P y x)
    (ht : ∀ a b : X, ∃ s : X → X, Function.Bijective s ∧
      (∀ x y, P x y ↔ P (s x) (s y)) ∧ s a = b) :
    Base (family X) (@esse X) (Lift (GraphLabels P)) :=
  lift_base a (GraphLabels P) (graph_cover P) (graph_symmetric P hs) (graph_action P ht)

theorem graph_recovers_edges {X : Type} (P : X → X → Prop)
    (hi : ∀ x, ¬ P x x) (x y : X) :
    Lift (GraphLabels P) false (some x) (some y) ↔ P x y := by
  constructor
  · intro h; exact h.2
  · intro h
    exact ⟨fun e => hi x (by simpa [e] using h),h⟩

-- A family of common reducts of arbitrarily large size, with two
-- genuinely different, proper, nonempty labelled expansions.
abbrev Grid (X : Type) := Bool × Bool × X

def Split {X : Type} : Bool → Grid X → Grid X → Prop :=
  GraphLabels (fun x y => x.1 = y.1)

def Overlap {X : Type} (g : Bool) (x y : Grid X) : Prop :=
  if g then x.1 ≠ y.1 ∨ x.2.1 = y.2.1 else x.1 = y.1 ∨ x.2.1 ≠ y.2.1

noncomputable def shift {X : Type} (a b x : Grid X) : Grid X :=
  (exchange a.1 b.1 x.1, exchange a.2.1 b.2.1 x.2.1, exchange a.2.2 b.2.2 x.2.2)

theorem shift_left {X : Type} (a b : Grid X) : shift a b a = b := by
  rcases b with ⟨b1,b2,b3⟩
  simp [shift,exchange_left]

theorem shift_invol {X : Type} (a b x : Grid X) : shift a b (shift a b x) = x := by
  rcases x with ⟨x1,x2,x3⟩
  simp [shift,exchange_involutive]

theorem shift_bijective {X : Type} (a b : Grid X) : Function.Bijective (shift a b) := by
  refine ⟨?_,fun x => ⟨shift a b x,shift_invol a b x⟩⟩
  intro x y h
  exact (shift_invol a b x).symm.trans ((congrArg (shift a b) h).trans (shift_invol a b y))

theorem exchange_eq_iff {X : Type} (a b x y : X) :
    x = y ↔ exchange a b x = exchange a b y := by
  constructor
  · exact congrArg (exchange a b)
  · intro h
    exact (exchange_involutive a b x).symm.trans
      ((congrArg (exchange a b) h).trans (exchange_involutive a b y))

theorem shift_first {X : Type} (a b x y : Grid X) :
    x.1 = y.1 ↔ (shift a b x).1 = (shift a b y).1 :=
  exchange_eq_iff a.1 b.1 x.1 y.1

theorem shift_second {X : Type} (a b x y : Grid X) :
    x.2.1 = y.2.1 ↔ (shift a b x).2.1 = (shift a b y).2.1 :=
  exchange_eq_iff a.2.1 b.2.1 x.2.1 y.2.1

theorem split_cover (X : Type) : Cover (@Split X) := graph_cover _

theorem split_symmetric (X : Type) : SymmetricLabels (@Split X) :=
  graph_symmetric _ (fun _ _ => ⟨Eq.symm,Eq.symm⟩)

theorem split_action (X : Type) : TransitiveAction (@Split X) := by
  apply graph_action
  intro a b
  exact ⟨shift a b,shift_bijective a b,shift_first a b,shift_left a b⟩

theorem overlap_cover (X : Type) : Cover (@Overlap X) := by
  intro x y _
  by_cases h : x.1 = y.1
  · exact ⟨false,Or.inl h⟩
  · exact ⟨true,Or.inl h⟩

theorem overlap_symmetric (X : Type) : SymmetricLabels (@Overlap X) := by
  intro g x y
  cases g
  · exact or_congr ⟨Eq.symm,Eq.symm⟩ ⟨Ne.symm,Ne.symm⟩
  · exact or_congr ⟨Ne.symm,Ne.symm⟩ ⟨Eq.symm,Eq.symm⟩

theorem overlap_action (X : Type) : TransitiveAction (@Overlap X) := by
  intro a b
  refine ⟨shift a b,shift_bijective a b,?_,shift_left a b⟩
  intro g x y
  cases g
  · exact or_congr (shift_first a b x y) (not_congr (shift_second a b x y))
  · exact or_congr (not_congr (shift_first a b x y)) (shift_second a b x y)

theorem split_base {X : Type} (a : X) : Base (family (Grid X)) (@esse (Grid X)) (Lift Split) :=
  lift_base (false,false,a) Split (split_cover X) (split_symmetric X) (split_action X)

theorem overlap_base {X : Type} (a : X) : Base (family (Grid X)) (@esse (Grid X)) (Lift Overlap) :=
  lift_base (false,false,a) Overlap (overlap_cover X) (overlap_symmetric X) (overlap_action X)

-- Both labels occur, and neither label covers all distinct root pairs.
def Rich {X : Type} (H : Bool → Option X → Option X → Prop) : Prop :=
  ∀ g, (∃ x y, H g x y) ∧ ∃ x y, esse x ∧ esse y ∧ x ≠ y ∧ ¬ H g x y

def a0 {X : Type} (a : X) : Option (Grid X) := some (false,false,a)
def a1 {X : Type} (a : X) : Option (Grid X) := some (false,true,a)
def a2 {X : Type} (a : X) : Option (Grid X) := some (true,false,a)
def a3 {X : Type} (a : X) : Option (Grid X) := some (true,true,a)

theorem split_rich {X : Type} (a : X) : Rich (Lift (@Split X)) := by
  intro g
  cases g
  · refine ⟨⟨a0 a,a1 a,?_⟩,⟨a0 a,a2 a,?_,?_,?_,?_⟩⟩ <;>
      simp [a0,a1,a2,Lift,Split,GraphLabels,esse]
  · refine ⟨⟨a0 a,a2 a,?_⟩,⟨a0 a,a1 a,?_,?_,?_,?_⟩⟩ <;>
      simp [a0,a1,a2,Lift,Split,GraphLabels,esse]

theorem overlap_rich {X : Type} (a : X) : Rich (Lift (@Overlap X)) := by
  intro g
  cases g
  · refine ⟨⟨a0 a,a1 a,?_⟩,⟨a0 a,a2 a,?_,?_,?_,?_⟩⟩ <;>
      simp [a0,a1,a2,Lift,Overlap,esse]
  · refine ⟨⟨a0 a,a2 a,?_⟩,⟨a0 a,a1 a,?_,?_,?_,?_⟩⟩ <;>
      simp [a0,a1,a2,Lift,Overlap,esse]

def HasOverlap {Y : Type} (H : Bool → Y → Y → Prop) : Prop :=
  ∃ x y, H false x y ∧ H true x y

theorem split_no_overlap (X : Type) : ¬ HasOverlap (Lift (@Split X)) := by
  rintro ⟨x,y,hf,ht⟩
  cases x with
  | none => exact hf.elim
  | some a =>
    cases y with
    | none => exact hf.elim
    | some b => exact ht.2 hf.2

theorem overlap_has_overlap {X : Type} (a : X) : HasOverlap (Lift (@Overlap X)) := by
  refine ⟨a0 a,a3 a,?_,?_⟩ <;> simp [a0,a3,Lift,Overlap]

-- Even a simultaneous bijective relabelling of objects and witness
-- labels cannot identify these two expansions. Surjectivity suffices
-- on the object map; injectivity suffices on the two-label map.
theorem no_relabel {X : Type} (a : X) (s : Option (Grid X) → Option (Grid X))
    (r : Bool → Bool) (hs : Function.Surjective s) (hr : Function.Injective r) :
    ¬ ∀ g x y, Lift (@Split X) g x y ↔ Lift (@Overlap X) (r g) (s x) (s y) := by
  intro h
  obtain ⟨u,v,hf,ht⟩ := overlap_has_overlap a
  obtain ⟨x,hx⟩ := hs u
  obtain ⟨y,hy⟩ := hs v
  have hall : ∀ g : Bool, Lift (@Split X) g x y := by
    intro g
    apply (h g x y).2
    rw [hx,hy]
    cases r g
    · exact hf
    · exact ht
  exact split_no_overlap X ⟨x,y,hall false,hall true⟩

-- Same domain, same E, same R, same cardinality, both rich, and no
-- isomorphism even allowing the label names to be permuted.
theorem rich_same_reduct_gap {X : Type} (a : X) :
    Base (family (Grid X)) (@esse (Grid X)) (Lift Split) ∧
    Base (family (Grid X)) (@esse (Grid X)) (Lift Overlap) ∧
    Rich (Lift (@Split X)) ∧ Rich (Lift (@Overlap X)) ∧
    ¬ HasOverlap (Lift (@Split X)) ∧ HasOverlap (Lift (@Overlap X)) ∧
    (∀ (s : Option (Grid X) → Option (Grid X)) (r : Bool → Bool),
      Function.Surjective s → Function.Injective r →
      ¬ ∀ g x y, Lift (@Split X) g x y ↔ Lift (@Overlap X) (r g) (s x) (s y)) :=
  ⟨split_base a,overlap_base a,split_rich a,overlap_rich a,split_no_overlap X,
    overlap_has_overlap a,fun s r hs hr => no_relabel a s r hs hr⟩

theorem four_root_cardinality :
    Nat.card {z : (family (Grid Unit)).D // esse z} = 4 := by
  calc
    Nat.card {z : (family (Grid Unit)).D // esse z} = Nat.card (Grid Unit) :=
      Nat.card_congr (rootEquiv (Grid Unit)).symm
    _ = 4 := by simp [Grid, Nat.card_prod]

theorem countable_grid_infinite : Infinite {z : (family (Grid Nat)).D // esse z} := by
  let f : Nat → {z : (family (Grid Nat)).D // esse z} :=
    fun n => ⟨some (false,false,n),some_esse _⟩
  apply Infinite.of_injective f
  intro x y h
  have h1 : (false,false,x) = (false,false,y) := Option.some.inj (congrArg Subtype.val h)
  exact congrArg (fun p : Grid Nat => p.2.2) h1

end OIT.UnifiedMetaphysicsPhase4

#print axioms OIT.UnifiedMetaphysicsPhase4.lift_sound
#print axioms OIT.UnifiedMetaphysicsPhase4.lift_total
#print axioms OIT.UnifiedMetaphysicsPhase4.lift_symmetric
#print axioms OIT.UnifiedMetaphysicsPhase4.lift_symmetry
#print axioms OIT.UnifiedMetaphysicsPhase4.lift_orbit
#print axioms OIT.UnifiedMetaphysicsPhase4.lift_base
#print axioms OIT.UnifiedMetaphysicsPhase4.graph_cover
#print axioms OIT.UnifiedMetaphysicsPhase4.graph_symmetric
#print axioms OIT.UnifiedMetaphysicsPhase4.graph_action
#print axioms OIT.UnifiedMetaphysicsPhase4.graph_base
#print axioms OIT.UnifiedMetaphysicsPhase4.graph_recovers_edges
#print axioms OIT.UnifiedMetaphysicsPhase4.shift_left
#print axioms OIT.UnifiedMetaphysicsPhase4.shift_invol
#print axioms OIT.UnifiedMetaphysicsPhase4.shift_bijective
#print axioms OIT.UnifiedMetaphysicsPhase4.exchange_eq_iff
#print axioms OIT.UnifiedMetaphysicsPhase4.shift_first
#print axioms OIT.UnifiedMetaphysicsPhase4.shift_second
#print axioms OIT.UnifiedMetaphysicsPhase4.split_cover
#print axioms OIT.UnifiedMetaphysicsPhase4.split_symmetric
#print axioms OIT.UnifiedMetaphysicsPhase4.split_action
#print axioms OIT.UnifiedMetaphysicsPhase4.overlap_cover
#print axioms OIT.UnifiedMetaphysicsPhase4.overlap_symmetric
#print axioms OIT.UnifiedMetaphysicsPhase4.overlap_action
#print axioms OIT.UnifiedMetaphysicsPhase4.split_base
#print axioms OIT.UnifiedMetaphysicsPhase4.overlap_base
#print axioms OIT.UnifiedMetaphysicsPhase4.split_rich
#print axioms OIT.UnifiedMetaphysicsPhase4.overlap_rich
#print axioms OIT.UnifiedMetaphysicsPhase4.split_no_overlap
#print axioms OIT.UnifiedMetaphysicsPhase4.overlap_has_overlap
#print axioms OIT.UnifiedMetaphysicsPhase4.no_relabel
#print axioms OIT.UnifiedMetaphysicsPhase4.rich_same_reduct_gap
#print axioms OIT.UnifiedMetaphysicsPhase4.four_root_cardinality
#print axioms OIT.UnifiedMetaphysicsPhase4.countable_grid_infinite
#eval Lean.versionString

/-! Phase V. The exact Phase I/II base identifies participation with all
    dependence; its participation soundness prohibits a chain of length two.
    We prove that obstruction first, then separate the root-participation
    reduct from a strict transitive, ranked dependence relation on the SAME
    domain. The original Phase II base holds on the flat reduct; it is NOT
    claimed to hold on the deep relation itself. -/
namespace OIT.UnifiedMetaphysicsPhase5
open OIT
open OIT.SimplicityTest (Root)
open OIT.ThomisticAudit (EsseBase ExactlyOne)
open OIT.UnifiedMetaphysicsAudit (Common UnifiedBase common_of_old)
open OIT.UnifiedMetaphysicsPhase2 (Base Orbit Symmetry simpleWitness simple_sound simple_total simple_symmetric simple_joint sym_invol build)

-- This obstruction uses the actual earlier definitions.
theorem exact_base_no_two_edges (m : Model) (E : m.D → Prop)
    (h : UnifiedBase m E) (x y z : m.D) (hxy : m.R x y) (hyz : m.R y z) : False :=
  (h.participationSound x y hxy).2.1.2 (h.participationSound y z hyz).1

-- Each root has rank zero; each of the n receivers has a distinct positive rank.
abbrev Domain (X : Type) (n : Nat) := X ⊕ Fin n

def esse {X : Type} {n : Nat} : Domain X n → Prop
  | Sum.inl _ => True
  | Sum.inr _ => False

def rank {X : Type} {n : Nat} : Domain X n → Nat
  | Sum.inl _ => 0
  | Sum.inr i => i.val + 1

abbrev deep (X : Type) (n : Nat) : Model where
  D := Domain X n
  R := fun x y => rank x < rank y
  sphere := fun _ => True
  marker := fun x => ¬ esse x

abbrev flat (X : Type) (n : Nat) : Model where
  D := Domain X n
  R := fun x y => esse x ∧ ¬ esse y
  sphere := fun _ => True
  marker := fun x => ¬ esse x

theorem rank_zero_iff {X : Type} {n : Nat} (x : Domain X n) : rank x = 0 ↔ esse x := by
  cases x <;> simp [rank,esse]

theorem rank_positive {X : Type} {n : Nat} (x : Domain X n) (h : ¬ esse x) : 0 < rank x := by
  cases x with
  | inl a => exact (h True.intro).elim
  | inr i => exact Nat.zero_lt_succ i.val

theorem rank_bound {X : Type} {n : Nat} (x : Domain X n) : rank x ≤ n := by
  cases x with
  | inl a => exact Nat.zero_le n
  | inr i => exact i.isLt

theorem flat_sub_deep {X : Type} {n : Nat} (x y : Domain X n) (h : (flat X n).R x y) : (deep X n).R x y := by
  change rank x < rank y
  rw [(rank_zero_iff x).2 h.1]
  exact rank_positive y h.2

theorem deep_basis (X : Type) (n : Nat) (a : X) (hn : 0 < n) : Basis (deep X n) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro x; exact Nat.lt_irrefl (rank x)
  · intro x y z hxy hyz; exact Nat.lt_trans hxy hyz
  · intro x y h; exact ⟨True.intro,True.intro⟩
  · exact ⟨Sum.inl a,True.intro⟩
  · exact ⟨Sum.inr ⟨0,hn⟩,fun h => h⟩
  · intro y hy; exact ⟨Sum.inl a,rank_positive y hy⟩

theorem deep_root (X : Type) (n : Nat) (a : X) (x : Domain X n) : Root (deep X n) x ↔ esse x := by
  constructor
  · intro h
    cases x with
    | inl b => exact True.intro
    | inr i => exact (h.2 ⟨Sum.inl a,Nat.zero_lt_succ i.val⟩).elim
  · intro h
    refine ⟨True.intro,?_⟩
    rintro ⟨y,hy⟩
    change rank y < rank x at hy
    rw [(rank_zero_iff x).2 h] at hy
    exact (Nat.not_lt_zero _ hy)

theorem deep_coverage (X : Type) (n : Nat) (a : X) : BridgeOmega (deep X n) := by
  intro x hx
  cases x with
  | inl b => exact ⟨Sum.inl b,True.intro,((deep_root X n a (Sum.inl b)).2 True.intro).2,Or.inl rfl⟩
  | inr i => exact ⟨Sum.inl a,True.intro,((deep_root X n a (Sum.inl a)).2 True.intro).2,Or.inr (Nat.zero_lt_succ i.val)⟩

theorem deep_esse (X : Type) (n : Nat) (a : X) (hn : 0 < n) :
    EsseBase (deep X n) (@esse X n) (fun x => ¬ esse x) (fun _ _ => False)
      (fun _ _ => False) (fun _ _ => False) (deep X n).R := by
  refine ⟨deep_basis X n a hn,deep_coverage X n a,?_,⟨Sum.inl a,True.intro⟩,?_,?_,?_⟩
  · exact ⟨fun x h => h,fun x y z h _ => h.elim⟩
  · intro x; exact (deep_root X n a x).symm
  · intro x hx; exact ⟨fun ⟨y,hy⟩ => hy,fun h => h hx⟩
  · intro x y hx hy
    refine ⟨fun h => h,fun h => h,?_⟩
    intro h
    change rank x < rank y at h
    rw [(rank_zero_iff x).2 hx,(rank_zero_iff y).2 hy] at h
    exact Nat.lt_irrefl 0 h

theorem flat_basis (X : Type) (n : Nat) (a : X) (hn : 0 < n) : Basis (flat X n) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro x h; exact h.2 h.1
  · intro x y z hxy hyz; exact (hxy.2 hyz.1).elim
  · intro x y h; exact ⟨True.intro,True.intro⟩
  · exact ⟨Sum.inl a,True.intro⟩
  · exact ⟨Sum.inr ⟨0,hn⟩,fun h => h⟩
  · intro y hy; exact ⟨Sum.inl a,True.intro,hy⟩

theorem flat_root (X : Type) (n : Nat) (a : X) (x : Domain X n) : Root (flat X n) x ↔ esse x := by
  constructor
  · intro h
    cases x with
    | inl b => exact True.intro
    | inr i => exact (h.2 ⟨Sum.inl a,True.intro,fun h => h⟩).elim
  · intro h; exact ⟨True.intro,fun ⟨y,hy⟩ => hy.2 h⟩

theorem flat_coverage (X : Type) (n : Nat) (a : X) : BridgeOmega (flat X n) := by
  intro x hx
  cases x with
  | inl b => exact ⟨Sum.inl b,True.intro,((flat_root X n a (Sum.inl b)).2 True.intro).2,Or.inl rfl⟩
  | inr i => exact ⟨Sum.inl a,True.intro,((flat_root X n a (Sum.inl a)).2 True.intro).2,Or.inr ⟨True.intro,fun h => h⟩⟩

theorem flat_old (X : Type) (n : Nat) (a : X) (hn : 0 < n) :
    EsseBase (flat X n) (@esse X n) (fun _ => False) (fun _ _ => False)
      (fun _ _ => False) (fun _ _ => False) (fun _ _ => False) := by
  refine ⟨flat_basis X n a hn,flat_coverage X n a,?_,⟨Sum.inl a,True.intro⟩,?_,?_,?_⟩
  · exact ⟨fun x h => h,fun x y z h _ => h.elim⟩
  · intro x; exact (flat_root X n a x).symm
  · intro x hx; exact ⟨fun ⟨y,hy⟩ => hy,fun h => h⟩
  · intro x y hx hy; exact ⟨fun h => h,fun h => h,fun h => h⟩

theorem flat_common (X : Type) (n : Nat) (a : X) (hn : 0 < n) : Common (flat X n) (@esse X n) :=
  common_of_old (flat X n) (@esse X n) (flat_old X n a hn) (fun _ => True.intro)
    (fun _ _ => Iff.rfl) ⟨Sum.inr ⟨0,hn⟩,fun h => h⟩

noncomputable def move {X : Type} {n : Nat} (a b : X) : Domain X n → Domain X n
  | Sum.inl x => Sum.inl (UnifiedMetaphysicsPhase3.exchange a b x)
  | Sum.inr i => Sum.inr i

theorem move_invol {X : Type} {n : Nat} (a b : X) (x : Domain X n) : move a b (move a b x) = x := by
  cases x with
  | inl c => exact congrArg Sum.inl (UnifiedMetaphysicsPhase3.exchange_involutive a b c)
  | inr i => rfl

theorem move_injective {X : Type} {n : Nat} (a b : X) : Function.Injective (@move X n a b) := by
  intro x y h
  exact (move_invol a b x).symm.trans ((congrArg (move a b) h).trans (move_invol a b y))

theorem move_esse {X : Type} {n : Nat} (a b : X) (x : Domain X n) : esse x ↔ esse (move a b x) := by
  cases x <;> exact Iff.rfl

theorem move_rank {X : Type} {n : Nat} (a b : X) (x : Domain X n) : rank (move a b x) = rank x := by
  cases x <;> rfl

theorem move_deep {X : Type} {n : Nat} (a b : X) (x y : Domain X n) :
    (deep X n).R x y ↔ (deep X n).R (move a b x) (move a b y) := by
  change (rank x < rank y) ↔ (rank (move a b x) < rank (move a b y))
  rw [move_rank,move_rank]

def witness (X : Type) (n : Nat) : Bool → Domain X n → Domain X n → Prop := simpleWitness (@esse X n)

theorem move_sym (X : Type) (n : Nat) (a b : X) : Symmetry (flat X n) (@esse X n) (witness X n) (move a b) :=
  sym_invol (m := flat X n) (E := @esse X n) (H := witness X n) (move a b)
    (move_invol a b) (move_esse a b) (simple_joint (@esse X n) (move a b) (move_injective a b) (move_esse a b))

theorem flat_orbit (X : Type) (n : Nat) : Orbit (flat X n) (@esse X n) (witness X n) := by
  intro x y hx hy
  cases x with
  | inr i => exact hx.elim
  | inl a =>
    cases y with
    | inr i => exact hy.elim
    | inl b => exact ⟨move a b,move_sym X n a b,congrArg Sum.inl (UnifiedMetaphysicsPhase3.exchange_left a b)⟩

theorem flat_base (X : Type) (n : Nat) (a : X) (hn : 0 < n) : Base (flat X n) (@esse X n) (witness X n) :=
  build (flat X n) (@esse X n) (witness X n) (flat_common X n a hn)
    (simple_sound _) (simple_total _) (simple_symmetric _) (flat_orbit X n)

-- Participation is a subrelation, not all dependence.
theorem deep_participation_sound (X : Type) (n : Nat) : ParticipationAudit.Sound (deep X n) (@esse X n) (flat X n).R := by
  intro x y h; exact ⟨h.1,⟨True.intro,h.2⟩,flat_sub_deep x y h⟩

theorem deep_participation_universal (X : Type) (n : Nat) : ParticipationAudit.Universal (deep X n) (@esse X n) (flat X n).R := by
  intro x y hx hy; exact ⟨hx,hy.2⟩

theorem deep_participation_total (X : Type) (n : Nat) (a : X) : ParticipationAudit.Total (deep X n) (@esse X n) (flat X n).R := by
  intro y hy; exact ⟨Sum.inl a,True.intro,hy.2⟩

theorem deep_actualization (X : Type) (n : Nat) (a : X) (hn : 0 < n) :
    ThomisticAudit.ActualizationBase (deep X n) (fun x => ¬ esse x) (deep X n).R := by
  refine ⟨fun _ _ h => h,?_,?_⟩
  · intro x y h hy
    change rank x < rank y at h
    rw [(rank_zero_iff y).2 hy] at h
    exact Nat.not_lt_zero _ h
  · exact ⟨Sum.inl a,Sum.inr ⟨0,hn⟩,by change 0 < 1; decide⟩

theorem deep_no_regress (X : Type) (n : Nat) : ¬ Extension.HasRegress (deep X n) := by
  rintro ⟨f,hf⟩
  have h : ∀ k : Nat, rank (f k) + k ≤ rank (f 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : rank (f (k+1)) < rank (f k) := hf k
      omega
  have hbad := h (rank (f 0) + 1)
  omega

theorem deep_wellFounded (X : Type) (n : Nat) : WellFounded (deep X n).R :=
  (measure (@rank X n)).wf

-- A chain of d edges is a finite prefix of a sequence, not a new axiom.
def Chain (m : Model) (d : Nat) : Prop := ∃ f : Nat → m.D, ∀ i, i < d → m.R (f i) (f (i+1))

def point (X : Type) (n : Nat) (a : X) (i : Nat) : Domain X n :=
  if h : 0 < i ∧ i ≤ n then Sum.inr ⟨i-1,by omega⟩ else Sum.inl a

theorem point_rank (X : Type) (n : Nat) (a : X) (i : Nat) (hi : i ≤ n) : rank (point X n a i) = i := by
  by_cases hp : 0 < i ∧ i ≤ n
  · simp only [point,dif_pos hp,rank]; omega
  · have hz : i = 0 := by omega
    subst i
    simp [point,rank]

theorem deep_chain (X : Type) (n : Nat) (a : X) : Chain (deep X n) n := by
  refine ⟨point X n a,?_⟩
  intro i hi
  change rank (point X n a i) < rank (point X n a (i+1))
  rw [point_rank X n a i (by omega),point_rank X n a (i+1) (by omega)]
  omega

theorem chain_bound (X : Type) (n d : Nat) (h : Chain (deep X n) d) : d ≤ n := by
  obtain ⟨f,hf⟩ := h
  have hl : ∀ i, i ≤ d → i ≤ rank (f i) := by
    intro i
    induction i with
    | zero => intro _; exact Nat.zero_le _
    | succ i ih =>
      intro hi
      have hprev := ih (by omega)
      have hstep : rank (f i) < rank (f (i+1)) := hf i (by omega)
      omega
  exact (hl d (Nat.le_refl d)).trans (rank_bound (f d))

theorem exact_depth (X : Type) (n : Nat) (a : X) : Chain (deep X n) n ∧ ¬ Chain (deep X n) (n+1) :=
  ⟨deep_chain X n a,by intro h; have hb := chain_bound X n (n+1) h; omega⟩

-- Full deep relational reduct: root profiles, dependence and witnesses.
open OIT.StructuralIndiscernibilityAudit (SFormula Scoped SEval)

theorem deep_indiscernible (X : Type) (n : Nat) (x y : Domain X n) (hx : esse x) (hy : esse y)
    (f : SFormula (Bool → Prop) (Option Bool)) (hf : Scoped 1 f)
    (ρ σ : Nat → Domain X n) (hr : ρ 0 = x) (ht : σ 0 = y) :
    SEval (UnifiedMetaphysicsPhase2.unary (deep X n) (@esse X n))
      (UnifiedMetaphysicsPhase2.binary (deep X n) (witness X n)) ρ f ↔
    SEval (UnifiedMetaphysicsPhase2.unary (deep X n) (@esse X n))
      (UnifiedMetaphysicsPhase2.binary (deep X n) (witness X n)) σ f := by
  cases x with
  | inr i => exact hx.elim
  | inl a =>
    cases y with
    | inr i => exact hy.elim
    | inl b =>
      let s : Domain X n → Domain X n := move a b
      have hs : Symmetry (deep X n) (@esse X n) (witness X n) s :=
        sym_invol (m := deep X n) (E := @esse X n) (H := witness X n)
          s (move_invol a b) (move_esse a b)
          (simple_joint (@esse X n) s (move_injective a b) (move_esse a b))
      have hu : ∀ u z, UnifiedMetaphysicsPhase2.unary (deep X n) (@esse X n) u z ↔
          UnifiedMetaphysicsPhase2.unary (deep X n) (@esse X n) u (s z) := by
        intro u z
        exact PropertyCompletenessAudit.pullback_invariant _ u z (s z) (UnifiedMetaphysicsPhase2.sym_profile hs z)
      have hb : ∀ k u v, UnifiedMetaphysicsPhase2.binary (deep X n) (witness X n) k u v ↔
          UnifiedMetaphysicsPhase2.binary (deep X n) (witness X n) k (s u) (s v) := by
        intro k u v
        cases k with
        | none => exact move_deep a b u v
        | some g => exact hs.joint g u v
      have h0 : σ 0 = s (ρ 0) := by
        rw [ht,hr]
        exact (congrArg Sum.inl (UnifiedMetaphysicsPhase3.exchange_left a b)).symm
      exact StructuralIndiscernibilityAudit.unary_orbit_indiscernible _ _ s hs.injective hs.surjective hu hb f hf ρ σ h0

-- An exact cardinal correspondence on the SAME domain for both relations.
def rootMap (X : Type) (n : Nat) (x : X) : {z : Domain X n // esse z} := ⟨Sum.inl x,True.intro⟩

theorem rootMap_injective (X : Type) (n : Nat) : Function.Injective (rootMap X n) := by
  intro x y h; exact Sum.inl.inj (congrArg Subtype.val h)

theorem rootMap_surjective (X : Type) (n : Nat) : Function.Surjective (rootMap X n) := by
  rintro ⟨z,hz⟩
  cases z with
  | inl x => exact ⟨x,Subtype.ext rfl⟩
  | inr i => exact hz.elim

noncomputable def rootEquiv (X : Type) (n : Nat) : X ≃ {z : Domain X n // esse z} :=
  Equiv.ofBijective (rootMap X n) ⟨rootMap_injective X n,rootMap_surjective X n⟩

-- This is a strengthened TWO-RELATION result, not the unmodified Phase II base on deep.
theorem arbitrary_cardinality_exact_depth (X : Type) (hX : Nonempty X) (n : Nat) (hn : 0 < n) :
    Base (flat X n) (@esse X n) (witness X n) ∧
    EsseBase (deep X n) (@esse X n) (fun x => ¬ esse x) (fun _ _ => False)
      (fun _ _ => False) (fun _ _ => False) (deep X n).R ∧
    ParticipationAudit.Sound (deep X n) (@esse X n) (flat X n).R ∧
    ParticipationAudit.Universal (deep X n) (@esse X n) (flat X n).R ∧
    ParticipationAudit.Total (deep X n) (@esse X n) (flat X n).R ∧
    ThomisticAudit.ActualizationBase (deep X n) (fun x => ¬ esse x) (deep X n).R ∧
    WellFounded (deep X n).R ∧ ¬ Extension.HasRegress (deep X n) ∧
    (Chain (deep X n) n ∧ ¬ Chain (deep X n) (n+1)) ∧
    Nonempty (X ≃ {z : Domain X n // esse z}) := by
  obtain ⟨a⟩ := hX
  exact ⟨flat_base X n a hn,deep_esse X n a hn,deep_participation_sound X n,
    deep_participation_universal X n,deep_participation_total X n a,deep_actualization X n a hn,
    deep_wellFounded X n,deep_no_regress X n,exact_depth X n a,⟨rootEquiv X n⟩⟩

theorem single_unique (n : Nat) : ExactlyOne (deep Unit n) (@esse Unit n) := by
  refine ⟨Sum.inl (),True.intro,?_⟩
  intro y hy
  cases y with
  | inl u => cases u; rfl
  | inr i => exact hy.elim

theorem twin_not_unique (n : Nat) : ¬ ExactlyOne (deep Bool n) (@esse Bool n) := by
  rintro ⟨x,hx,hall⟩
  have h : (Sum.inl false : Domain Bool n) = Sum.inl true := (hall (Sum.inl false) True.intro).trans (hall (Sum.inl true) True.intro).symm
  have he : false = true := Sum.inl.inj h
  cases he

theorem deep_uniqueness_independent (n : Nat) (hn : 0 < n) :
    (∃ (m : Model) (E : m.D → Prop), EsseBase m E (fun x => ¬ E x) (fun _ _ => False)
      (fun _ _ => False) (fun _ _ => False) m.R ∧ WellFounded m.R ∧ Chain m n ∧ ¬ Chain m (n+1) ∧ ExactlyOne m E) ∧
    (∃ (m : Model) (E : m.D → Prop), EsseBase m E (fun x => ¬ E x) (fun _ _ => False)
      (fun _ _ => False) (fun _ _ => False) m.R ∧ WellFounded m.R ∧ Chain m n ∧ ¬ Chain m (n+1) ∧ ¬ ExactlyOne m E) := by
  exact ⟨⟨deep Unit n,@esse Unit n,deep_esse Unit n () hn,deep_wellFounded Unit n,
      deep_chain Unit n (), (exact_depth Unit n ()).2,single_unique n⟩,
    ⟨deep Bool n,@esse Bool n,deep_esse Bool n false hn,deep_wellFounded Bool n,
      deep_chain Bool n false,(exact_depth Bool n false).2,twin_not_unique n⟩⟩


-- The expanded class is a single class of two-relation structures.
abbrev participationReduct (m : Model) (E : m.D → Prop) : Model where
  D := m.D
  R := fun x y => E x ∧ ¬ E y
  sphere := m.sphere
  marker := m.marker

structure ExpandedBase (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop) : Prop where
  flatBase : Base (participationReduct m E) E H
  esseBase : EsseBase m E (fun x => ¬ E x) (fun _ _ => False)
    (fun _ _ => False) (fun _ _ => False) m.R
  sound : ParticipationAudit.Sound m E (participationReduct m E).R
  universal : ParticipationAudit.Universal m E (participationReduct m E).R
  total : ParticipationAudit.Total m E (participationReduct m E).R
  actualization : ThomisticAudit.ActualizationBase m (fun x => ¬ E x) m.R
  wellFounded : WellFounded m.R
  noRegress : ¬ Extension.HasRegress m
  indiscernible : ∀ x y, E x → E y → ∀ (f : SFormula (Bool → Prop) (Option Bool)), Scoped 1 f →
    ∀ (ρ σ : Nat → m.D), ρ 0 = x → σ 0 = y →
      (SEval (UnifiedMetaphysicsPhase2.unary m E) (UnifiedMetaphysicsPhase2.binary m H) ρ f ↔
       SEval (UnifiedMetaphysicsPhase2.unary m E) (UnifiedMetaphysicsPhase2.binary m H) σ f)

theorem family_expanded (X : Type) (n : Nat) (a : X) (hn : 0 < n) :
    ExpandedBase (deep X n) (@esse X n) (witness X n) := by
  exact ⟨flat_base X n a hn,deep_esse X n a hn,deep_participation_sound X n,
    deep_participation_universal X n,deep_participation_total X n a,deep_actualization X n a hn,
    deep_wellFounded X n,deep_no_regress X n,deep_indiscernible X n⟩

theorem expanded_arbitrary_cardinality_depth (X : Type) (hX : Nonempty X) (n : Nat) (hn : 0 < n) :
    ∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ Chain m n ∧ ¬ Chain m (n+1) ∧ Nonempty (X ≃ {z : m.D // E z}) := by
  obtain ⟨a⟩ := hX
  exact ⟨deep X n,@esse X n,witness X n,family_expanded X n a hn,deep_chain X n a,
    (exact_depth X n a).2,⟨rootEquiv X n⟩⟩

theorem expanded_uniqueness_independent (n : Nat) (hn : 0 < n) :
    (∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ Chain m n ∧ ¬ Chain m (n+1) ∧ ExactlyOne m E) ∧
    (∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ Chain m n ∧ ¬ Chain m (n+1) ∧ ¬ ExactlyOne m E) :=
  ⟨⟨deep Unit n,@esse Unit n,witness Unit n,family_expanded Unit n () hn,
    deep_chain Unit n (), (exact_depth Unit n ()).2,single_unique n⟩,
   ⟨deep Bool n,@esse Bool n,witness Bool n,family_expanded Bool n false hn,
    deep_chain Bool n false,(exact_depth Bool n false).2,twin_not_unique n⟩⟩

theorem exact_base_excludes_depth_two (m : Model) (E : m.D → Prop) (h : UnifiedBase m E) : ¬ Chain m 2 := by
  rintro ⟨f,hf⟩
  exact exact_base_no_two_edges m E h (f 0) (f 1) (f 2) (hf 0 (by decide)) (hf 1 (by decide))

end OIT.UnifiedMetaphysicsPhase5

#print axioms OIT.UnifiedMetaphysicsPhase5.exact_base_no_two_edges
#print axioms OIT.UnifiedMetaphysicsPhase5.rank_zero_iff
#print axioms OIT.UnifiedMetaphysicsPhase5.rank_positive
#print axioms OIT.UnifiedMetaphysicsPhase5.rank_bound
#print axioms OIT.UnifiedMetaphysicsPhase5.flat_sub_deep
#print axioms OIT.UnifiedMetaphysicsPhase5.deep_basis
#print axioms OIT.UnifiedMetaphysicsPhase5.deep_root
#print axioms OIT.UnifiedMetaphysicsPhase5.deep_coverage
#print axioms OIT.UnifiedMetaphysicsPhase5.deep_esse
#print axioms OIT.UnifiedMetaphysicsPhase5.flat_basis
#print axioms OIT.UnifiedMetaphysicsPhase5.flat_root
#print axioms OIT.UnifiedMetaphysicsPhase5.flat_coverage
#print axioms OIT.UnifiedMetaphysicsPhase5.flat_old
#print axioms OIT.UnifiedMetaphysicsPhase5.flat_common
#print axioms OIT.UnifiedMetaphysicsPhase5.move_invol
#print axioms OIT.UnifiedMetaphysicsPhase5.move_injective
#print axioms OIT.UnifiedMetaphysicsPhase5.move_esse
#print axioms OIT.UnifiedMetaphysicsPhase5.move_rank
#print axioms OIT.UnifiedMetaphysicsPhase5.move_deep
#print axioms OIT.UnifiedMetaphysicsPhase5.move_sym
#print axioms OIT.UnifiedMetaphysicsPhase5.flat_orbit
#print axioms OIT.UnifiedMetaphysicsPhase5.flat_base
#print axioms OIT.UnifiedMetaphysicsPhase5.deep_participation_sound
#print axioms OIT.UnifiedMetaphysicsPhase5.deep_participation_universal
#print axioms OIT.UnifiedMetaphysicsPhase5.deep_participation_total
#print axioms OIT.UnifiedMetaphysicsPhase5.deep_actualization
#print axioms OIT.UnifiedMetaphysicsPhase5.deep_no_regress
#print axioms OIT.UnifiedMetaphysicsPhase5.deep_wellFounded
#print axioms OIT.UnifiedMetaphysicsPhase5.point_rank
#print axioms OIT.UnifiedMetaphysicsPhase5.deep_chain
#print axioms OIT.UnifiedMetaphysicsPhase5.chain_bound
#print axioms OIT.UnifiedMetaphysicsPhase5.exact_depth
#print axioms OIT.UnifiedMetaphysicsPhase5.deep_indiscernible
#print axioms OIT.UnifiedMetaphysicsPhase5.rootMap_injective
#print axioms OIT.UnifiedMetaphysicsPhase5.rootMap_surjective
#print axioms OIT.UnifiedMetaphysicsPhase5.arbitrary_cardinality_exact_depth
#print axioms OIT.UnifiedMetaphysicsPhase5.single_unique
#print axioms OIT.UnifiedMetaphysicsPhase5.twin_not_unique
#print axioms OIT.UnifiedMetaphysicsPhase5.deep_uniqueness_independent
#print axioms OIT.UnifiedMetaphysicsPhase5.family_expanded
#print axioms OIT.UnifiedMetaphysicsPhase5.expanded_arbitrary_cardinality_depth
#print axioms OIT.UnifiedMetaphysicsPhase5.expanded_uniqueness_independent
#print axioms OIT.UnifiedMetaphysicsPhase5.exact_base_excludes_depth_two
#print axioms OIT.UnifiedMetaphysicsPhase5.rootEquiv
#eval Lean.versionString


namespace OIT.UnifiedMetaphysicsPhase6
open OIT
open OIT.SimplicityTest (Root)
open OIT.ThomisticAudit (EsseBase ExactlyOne)
open OIT.UnifiedMetaphysicsAudit (Common UnifiedBase common_of_old)
open OIT.UnifiedMetaphysicsPhase2 (Base Orbit Symmetry simpleWitness simple_sound simple_total simple_symmetric simple_joint sym_invol build)

open OIT.UnifiedMetaphysicsPhase5 (ExpandedBase Chain)
open OIT.StructuralIndiscernibilityAudit (SFormula Scoped SEval)

abbrev Domain (X : Type) := X ⊕ Nat

def esse {X : Type} : Domain X → Prop
  | Sum.inl _ => True
  | Sum.inr _ => False

def rank {X : Type} : Domain X → Nat
  | Sum.inl _ => 0
  | Sum.inr i => i + 1

abbrev deep (X : Type) : Model where
  D := Domain X
  R := fun x y => rank x < rank y
  sphere := fun _ => True
  marker := fun x => ¬ esse x

abbrev flat (X : Type) : Model where
  D := Domain X
  R := fun x y => esse x ∧ ¬ esse y
  sphere := fun _ => True
  marker := fun x => ¬ esse x

theorem rank_zero_iff {X : Type} (x : Domain X) : rank x = 0 ↔ esse x := by
  cases x <;> simp [rank,esse]

theorem rank_positive {X : Type} (x : Domain X) (h : ¬ esse x) : 0 < rank x := by
  cases x with
  | inl a => exact (h True.intro).elim
  | inr i => exact Nat.zero_lt_succ i

theorem flat_sub_deep {X : Type} (x y : Domain X) (h : (flat X).R x y) : (deep X).R x y := by
  change rank x < rank y
  rw [(rank_zero_iff x).2 h.1]
  exact rank_positive y h.2

theorem deep_basis (X : Type) (a : X) : Basis (deep X) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro x; exact Nat.lt_irrefl (rank x)
  · intro x y z hxy hyz; exact Nat.lt_trans hxy hyz
  · intro x y h; exact ⟨True.intro,True.intro⟩
  · exact ⟨Sum.inl a,True.intro⟩
  · exact ⟨Sum.inr 0,fun h => h⟩
  · intro y hy; exact ⟨Sum.inl a,rank_positive y hy⟩

theorem deep_root (X : Type) (a : X) (x : Domain X) : Root (deep X) x ↔ esse x := by
  constructor
  · intro h
    cases x with
    | inl b => exact True.intro
    | inr i => exact (h.2 ⟨Sum.inl a,Nat.zero_lt_succ i⟩).elim
  · intro h
    refine ⟨True.intro,?_⟩
    rintro ⟨y,hy⟩
    change rank y < rank x at hy
    rw [(rank_zero_iff x).2 h] at hy
    exact (Nat.not_lt_zero _ hy)

theorem deep_coverage (X : Type) (a : X) : BridgeOmega (deep X) := by
  intro x hx
  cases x with
  | inl b => exact ⟨Sum.inl b,True.intro,((deep_root X a (Sum.inl b)).2 True.intro).2,Or.inl rfl⟩
  | inr i => exact ⟨Sum.inl a,True.intro,((deep_root X a (Sum.inl a)).2 True.intro).2,Or.inr (Nat.zero_lt_succ i)⟩

theorem deep_esse (X : Type) (a : X) :
    EsseBase (deep X) (@esse X) (fun x => ¬ esse x) (fun _ _ => False)
      (fun _ _ => False) (fun _ _ => False) (deep X).R := by
  refine ⟨deep_basis X a,deep_coverage X a,?_,⟨Sum.inl a,True.intro⟩,?_,?_,?_⟩
  · exact ⟨fun x h => h,fun x y z h _ => h.elim⟩
  · intro x; exact (deep_root X a x).symm
  · intro x hx; exact ⟨fun ⟨y,hy⟩ => hy,fun h => h hx⟩
  · intro x y hx hy
    refine ⟨fun h => h,fun h => h,?_⟩
    intro h
    change rank x < rank y at h
    rw [(rank_zero_iff x).2 hx,(rank_zero_iff y).2 hy] at h
    exact Nat.lt_irrefl 0 h

theorem flat_basis (X : Type) (a : X) : Basis (flat X) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro x h; exact h.2 h.1
  · intro x y z hxy hyz; exact (hxy.2 hyz.1).elim
  · intro x y h; exact ⟨True.intro,True.intro⟩
  · exact ⟨Sum.inl a,True.intro⟩
  · exact ⟨Sum.inr 0,fun h => h⟩
  · intro y hy; exact ⟨Sum.inl a,True.intro,hy⟩

theorem flat_root (X : Type) (a : X) (x : Domain X) : Root (flat X) x ↔ esse x := by
  constructor
  · intro h
    cases x with
    | inl b => exact True.intro
    | inr i => exact (h.2 ⟨Sum.inl a,True.intro,fun h => h⟩).elim
  · intro h; exact ⟨True.intro,fun ⟨y,hy⟩ => hy.2 h⟩

theorem flat_coverage (X : Type) (a : X) : BridgeOmega (flat X) := by
  intro x hx
  cases x with
  | inl b => exact ⟨Sum.inl b,True.intro,((flat_root X a (Sum.inl b)).2 True.intro).2,Or.inl rfl⟩
  | inr i => exact ⟨Sum.inl a,True.intro,((flat_root X a (Sum.inl a)).2 True.intro).2,Or.inr ⟨True.intro,fun h => h⟩⟩

theorem flat_old (X : Type) (a : X) :
    EsseBase (flat X) (@esse X) (fun _ => False) (fun _ _ => False)
      (fun _ _ => False) (fun _ _ => False) (fun _ _ => False) := by
  refine ⟨flat_basis X a,flat_coverage X a,?_,⟨Sum.inl a,True.intro⟩,?_,?_,?_⟩
  · exact ⟨fun x h => h,fun x y z h _ => h.elim⟩
  · intro x; exact (flat_root X a x).symm
  · intro x hx; exact ⟨fun ⟨y,hy⟩ => hy,fun h => h⟩
  · intro x y hx hy; exact ⟨fun h => h,fun h => h,fun h => h⟩

theorem flat_common (X : Type) (a : X) : Common (flat X) (@esse X) :=
  common_of_old (flat X) (@esse X) (flat_old X a) (fun _ => True.intro)
    (fun _ _ => Iff.rfl) ⟨Sum.inr 0,fun h => h⟩

noncomputable def move {X : Type} (a b : X) : Domain X → Domain X
  | Sum.inl x => Sum.inl (UnifiedMetaphysicsPhase3.exchange a b x)
  | Sum.inr i => Sum.inr i

theorem move_invol {X : Type} (a b : X) (x : Domain X) : move a b (move a b x) = x := by
  cases x with
  | inl c => exact congrArg Sum.inl (UnifiedMetaphysicsPhase3.exchange_involutive a b c)
  | inr i => rfl

theorem move_injective {X : Type} (a b : X) : Function.Injective (@move X a b) := by
  intro x y h
  exact (move_invol a b x).symm.trans ((congrArg (move a b) h).trans (move_invol a b y))

theorem move_esse {X : Type} (a b : X) (x : Domain X) : esse x ↔ esse (move a b x) := by
  cases x <;> exact Iff.rfl

theorem move_rank {X : Type} (a b : X) (x : Domain X) : rank (move a b x) = rank x := by
  cases x <;> rfl

theorem move_deep {X : Type} (a b : X) (x y : Domain X) :
    (deep X).R x y ↔ (deep X).R (move a b x) (move a b y) := by
  change (rank x < rank y) ↔ (rank (move a b x) < rank (move a b y))
  rw [move_rank,move_rank]

def witness (X : Type) : Bool → Domain X → Domain X → Prop := simpleWitness (@esse X)

theorem move_sym (X : Type) (a b : X) : Symmetry (flat X) (@esse X) (witness X) (move a b) :=
  sym_invol (m := flat X) (E := @esse X) (H := witness X) (move a b)
    (move_invol a b) (move_esse a b) (simple_joint (@esse X) (move a b) (move_injective a b) (move_esse a b))

theorem flat_orbit (X : Type) : Orbit (flat X) (@esse X) (witness X) := by
  intro x y hx hy
  cases x with
  | inr i => exact hx.elim
  | inl a =>
    cases y with
    | inr i => exact hy.elim
    | inl b => exact ⟨move a b,move_sym X a b,congrArg Sum.inl (UnifiedMetaphysicsPhase3.exchange_left a b)⟩

theorem flat_base (X : Type) (a : X) : Base (flat X) (@esse X) (witness X) :=
  build (flat X) (@esse X) (witness X) (flat_common X a)
    (simple_sound _) (simple_total _) (simple_symmetric _) (flat_orbit X)

theorem deep_participation_sound (X : Type) : ParticipationAudit.Sound (deep X) (@esse X) (flat X).R := by
  intro x y h; exact ⟨h.1,⟨True.intro,h.2⟩,flat_sub_deep x y h⟩

theorem deep_participation_universal (X : Type) : ParticipationAudit.Universal (deep X) (@esse X) (flat X).R := by
  intro x y hx hy; exact ⟨hx,hy.2⟩

theorem deep_participation_total (X : Type) (a : X) : ParticipationAudit.Total (deep X) (@esse X) (flat X).R := by
  intro y hy; exact ⟨Sum.inl a,True.intro,hy.2⟩

theorem deep_actualization (X : Type) (a : X) :
    ThomisticAudit.ActualizationBase (deep X) (fun x => ¬ esse x) (deep X).R := by
  refine ⟨fun _ _ h => h,?_,?_⟩
  · intro x y h hy
    change rank x < rank y at h
    rw [(rank_zero_iff y).2 hy] at h
    exact Nat.not_lt_zero _ h
  · exact ⟨Sum.inl a,Sum.inr 0,by change 0 < 1; decide⟩

theorem deep_no_regress (X : Type) : ¬ Extension.HasRegress (deep X) := by
  rintro ⟨f,hf⟩
  have h : ∀ k : Nat, rank (f k) + k ≤ rank (f 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : rank (f (k+1)) < rank (f k) := hf k
      omega
  have hbad := h (rank (f 0) + 1)
  omega

theorem deep_wellFounded (X : Type) : WellFounded (deep X).R :=
  (measure (@rank X)).wf

theorem deep_indiscernible (X : Type) (x y : Domain X) (hx : esse x) (hy : esse y)
    (f : SFormula (Bool → Prop) (Option Bool)) (hf : Scoped 1 f)
    (ρ σ : Nat → Domain X) (hr : ρ 0 = x) (ht : σ 0 = y) :
    SEval (UnifiedMetaphysicsPhase2.unary (deep X) (@esse X))
      (UnifiedMetaphysicsPhase2.binary (deep X) (witness X)) ρ f ↔
    SEval (UnifiedMetaphysicsPhase2.unary (deep X) (@esse X))
      (UnifiedMetaphysicsPhase2.binary (deep X) (witness X)) σ f := by
  cases x with
  | inr i => exact hx.elim
  | inl a =>
    cases y with
    | inr i => exact hy.elim
    | inl b =>
      let s : Domain X → Domain X := move a b
      have hs : Symmetry (deep X) (@esse X) (witness X) s :=
        sym_invol (m := deep X) (E := @esse X) (H := witness X)
          s (move_invol a b) (move_esse a b)
          (simple_joint (@esse X) s (move_injective a b) (move_esse a b))
      have hu : ∀ u z, UnifiedMetaphysicsPhase2.unary (deep X) (@esse X) u z ↔
          UnifiedMetaphysicsPhase2.unary (deep X) (@esse X) u (s z) := by
        intro u z
        exact PropertyCompletenessAudit.pullback_invariant _ u z (s z) (UnifiedMetaphysicsPhase2.sym_profile hs z)
      have hb : ∀ k u v, UnifiedMetaphysicsPhase2.binary (deep X) (witness X) k u v ↔
          UnifiedMetaphysicsPhase2.binary (deep X) (witness X) k (s u) (s v) := by
        intro k u v
        cases k with
        | none => exact move_deep a b u v
        | some g => exact hs.joint g u v
      have h0 : σ 0 = s (ρ 0) := by
        rw [ht,hr]
        exact (congrArg Sum.inl (UnifiedMetaphysicsPhase3.exchange_left a b)).symm
      exact StructuralIndiscernibilityAudit.unary_orbit_indiscernible _ _ s hs.injective hs.surjective hu hb f hf ρ σ h0

def rootMap (X : Type) (x : X) : {z : Domain X // esse z} := ⟨Sum.inl x,True.intro⟩

theorem rootMap_injective (X : Type) : Function.Injective (rootMap X) := by
  intro x y h; exact Sum.inl.inj (congrArg Subtype.val h)

theorem rootMap_surjective (X : Type) : Function.Surjective (rootMap X) := by
  rintro ⟨z,hz⟩
  cases z with
  | inl x => exact ⟨x,Subtype.ext rfl⟩
  | inr i => exact hz.elim

noncomputable def rootEquiv (X : Type) : X ≃ {z : Domain X // esse z} :=
  Equiv.ofBijective (rootMap X) ⟨rootMap_injective X,rootMap_surjective X⟩

theorem single_unique : ExactlyOne (deep Unit) (@esse Unit) := by
  refine ⟨Sum.inl (),True.intro,?_⟩
  intro y hy
  cases y with
  | inl u => cases u; rfl
  | inr i => exact hy.elim

theorem twin_not_unique : ¬ ExactlyOne (deep Bool) (@esse Bool) := by
  rintro ⟨x,hx,hall⟩
  have h : (Sum.inl false : Domain Bool) = Sum.inl true := (hall (Sum.inl false) True.intro).trans (hall (Sum.inl true) True.intro).symm
  have he : false = true := Sum.inl.inj h
  cases he

theorem family_expanded (X : Type) (a : X) :
    ExpandedBase (deep X) (@esse X) (witness X) := by
  exact ⟨flat_base X a,deep_esse X a,deep_participation_sound X,
    deep_participation_universal X,deep_participation_total X a,deep_actualization X a,
    deep_wellFounded X,deep_no_regress X,deep_indiscernible X⟩

-- One fixed model realizes all finite chain lengths, even from each root.
def point (X : Type) (a : X) : Nat → Domain X
  | 0 => Sum.inl a
  | k+1 => Sum.inr k

theorem point_rank (X : Type) (a : X) (i : Nat) : rank (point X a i) = i := by
  cases i <;> rfl

theorem ascending_chain (X : Type) (a : X) : ∀ i, (deep X).R (point X a i) (point X a (i+1)) := by
  intro i
  change rank (point X a i) < rank (point X a (i+1))
  rw [point_rank,point_rank]
  exact Nat.lt_succ_self i

theorem every_finite_chain (X : Type) (a : X) (d : Nat) : Chain (deep X) d :=
  ⟨point X a,fun i _ => ascending_chain X a i⟩

def UnboundedDepth (m : Model) : Prop := ∀ d : Nat, Chain m d

theorem unbounded_depth (X : Type) (a : X) : UnboundedDepth (deep X) :=
  every_finite_chain X a

theorem no_global_bound (X : Type) (a : X) : ¬ ∃ n : Nat, ∀ d, Chain (deep X) d → d ≤ n := by
  rintro ⟨n,hn⟩
  have h := hn (n+1) (every_finite_chain X a (n+1))
  omega

theorem no_maximal_rank (X : Type) (x : Domain X) : ∃ y : Domain X, (deep X).R x y := by
  refine ⟨Sum.inr (rank x),?_⟩
  exact Nat.lt_succ_self (rank x)

-- Local bound: the initial node of a descending chain bounds its length.
def DescendingFrom (m : Model) (x : m.D) (d : Nat) : Prop :=
  ∃ f : Nat → m.D, f 0 = x ∧ ∀ i, i < d → m.R (f (i+1)) (f i)

theorem local_descent_bound (X : Type) (x : Domain X) (d : Nat)
    (h : DescendingFrom (deep X) x d) : d ≤ rank x := by
  obtain ⟨f,h0,hf⟩ := h
  have hb : ∀ i, i ≤ d → rank (f i) + i ≤ rank x := by
    intro i
    induction i with
    | zero => intro _; simp [h0]
    | succ i ih =>
      intro hi
      have hp := ih (by omega)
      have hs : rank (f (i+1)) < rank (f i) := hf i (by omega)
      omega
  have hd := hb d (Nat.le_refl d)
  omega

theorem local_bound_exists (X : Type) (x : Domain X) :
    ∃ n : Nat, ∀ d, DescendingFrom (deep X) x d → d ≤ n :=
  ⟨rank x,fun d h => local_descent_bound X x d h⟩

theorem unbounded_wellFounded (X : Type) (a : X) :
    UnboundedDepth (deep X) ∧ WellFounded (deep X).R ∧ ¬ Extension.HasRegress (deep X) :=
  ⟨unbounded_depth X a,deep_wellFounded X,deep_no_regress X⟩

-- Phase V's exact ExpandedBase, unchanged; only the depth condition changes.
theorem expanded_arbitrary_cardinality_unbounded_depth (X : Type) (hX : Nonempty X) :
    ∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ UnboundedDepth m ∧ Nonempty (X ≃ {z : m.D // E z}) := by
  obtain ⟨a⟩ := hX
  exact ⟨deep X,@esse X,witness X,family_expanded X a,unbounded_depth X a,⟨rootEquiv X⟩⟩

theorem expanded_uniqueness_independent :
    (∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ UnboundedDepth m ∧ ExactlyOne m E) ∧
    (∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ UnboundedDepth m ∧ ¬ ExactlyOne m E) :=
  ⟨⟨deep Unit,@esse Unit,witness Unit,family_expanded Unit (),unbounded_depth Unit (),single_unique⟩,
   ⟨deep Bool,@esse Bool,witness Bool,family_expanded Bool false,unbounded_depth Bool false,twin_not_unique⟩⟩

theorem original_base_excludes_unbounded (m : Model) (E : m.D → Prop) (h : UnifiedBase m E) :
    ¬ UnboundedDepth m := by
  intro hu
  exact UnifiedMetaphysicsPhase5.exact_base_excludes_depth_two m E h (hu 2)

end OIT.UnifiedMetaphysicsPhase6

#print axioms OIT.UnifiedMetaphysicsPhase6.rank_zero_iff
#print axioms OIT.UnifiedMetaphysicsPhase6.rank_positive
#print axioms OIT.UnifiedMetaphysicsPhase6.flat_sub_deep
#print axioms OIT.UnifiedMetaphysicsPhase6.deep_basis
#print axioms OIT.UnifiedMetaphysicsPhase6.deep_root
#print axioms OIT.UnifiedMetaphysicsPhase6.deep_coverage
#print axioms OIT.UnifiedMetaphysicsPhase6.deep_esse
#print axioms OIT.UnifiedMetaphysicsPhase6.flat_basis
#print axioms OIT.UnifiedMetaphysicsPhase6.flat_root
#print axioms OIT.UnifiedMetaphysicsPhase6.flat_coverage
#print axioms OIT.UnifiedMetaphysicsPhase6.flat_old
#print axioms OIT.UnifiedMetaphysicsPhase6.flat_common
#print axioms OIT.UnifiedMetaphysicsPhase6.move_invol
#print axioms OIT.UnifiedMetaphysicsPhase6.move_injective
#print axioms OIT.UnifiedMetaphysicsPhase6.move_esse
#print axioms OIT.UnifiedMetaphysicsPhase6.move_rank
#print axioms OIT.UnifiedMetaphysicsPhase6.move_deep
#print axioms OIT.UnifiedMetaphysicsPhase6.move_sym
#print axioms OIT.UnifiedMetaphysicsPhase6.flat_orbit
#print axioms OIT.UnifiedMetaphysicsPhase6.flat_base
#print axioms OIT.UnifiedMetaphysicsPhase6.deep_participation_sound
#print axioms OIT.UnifiedMetaphysicsPhase6.deep_participation_universal
#print axioms OIT.UnifiedMetaphysicsPhase6.deep_participation_total
#print axioms OIT.UnifiedMetaphysicsPhase6.deep_actualization
#print axioms OIT.UnifiedMetaphysicsPhase6.deep_no_regress
#print axioms OIT.UnifiedMetaphysicsPhase6.deep_wellFounded
#print axioms OIT.UnifiedMetaphysicsPhase6.deep_indiscernible
#print axioms OIT.UnifiedMetaphysicsPhase6.rootMap_injective
#print axioms OIT.UnifiedMetaphysicsPhase6.rootMap_surjective
#print axioms OIT.UnifiedMetaphysicsPhase6.single_unique
#print axioms OIT.UnifiedMetaphysicsPhase6.twin_not_unique
#print axioms OIT.UnifiedMetaphysicsPhase6.family_expanded
#print axioms OIT.UnifiedMetaphysicsPhase6.point_rank
#print axioms OIT.UnifiedMetaphysicsPhase6.ascending_chain
#print axioms OIT.UnifiedMetaphysicsPhase6.every_finite_chain
#print axioms OIT.UnifiedMetaphysicsPhase6.unbounded_depth
#print axioms OIT.UnifiedMetaphysicsPhase6.no_global_bound
#print axioms OIT.UnifiedMetaphysicsPhase6.no_maximal_rank
#print axioms OIT.UnifiedMetaphysicsPhase6.local_descent_bound
#print axioms OIT.UnifiedMetaphysicsPhase6.local_bound_exists
#print axioms OIT.UnifiedMetaphysicsPhase6.unbounded_wellFounded
#print axioms OIT.UnifiedMetaphysicsPhase6.expanded_arbitrary_cardinality_unbounded_depth
#print axioms OIT.UnifiedMetaphysicsPhase6.expanded_uniqueness_independent
#print axioms OIT.UnifiedMetaphysicsPhase6.original_base_excludes_unbounded
#print axioms OIT.UnifiedMetaphysicsPhase6.rootEquiv
#eval Lean.versionString


namespace OIT.UnifiedMetaphysicsPhase7
open OIT
open OIT.SimplicityTest (Root)
open OIT.ThomisticAudit (EsseBase ExactlyOne)
open OIT.UnifiedMetaphysicsAudit (Common UnifiedBase common_of_old)
open OIT.UnifiedMetaphysicsPhase2 (Base Orbit Symmetry simpleWitness simple_sound simple_total simple_symmetric simple_joint sym_invol build)

open OIT.UnifiedMetaphysicsPhase5 (ExpandedBase Chain)
open OIT.StructuralIndiscernibilityAudit (SFormula Scoped SEval)

abbrev Domain (X : Type) := X ⊕ Option Nat

def esse {X : Type} : Domain X → Prop
  | Sum.inl _ => True
  | Sum.inr _ => False

def rank {X : Type} : Domain X → Nat
  | Sum.inl _ => 0
  | Sum.inr (some i) => i + 1
  | Sum.inr none => 1

def isTop {X : Type} : Domain X → Prop
  | Sum.inl _ => False
  | Sum.inr (some _) => False
  | Sum.inr none => True

def apex (X : Type) : Domain X := Sum.inr none

abbrev deep (X : Type) : Model where
  D := Domain X
  R := fun x y => ¬ isTop x ∧ (isTop y ∨ rank x < rank y)
  sphere := fun _ => True
  marker := fun x => ¬ esse x

abbrev flat (X : Type) : Model where
  D := Domain X
  R := fun x y => esse x ∧ ¬ esse y
  sphere := fun _ => True
  marker := fun x => ¬ esse x

theorem rank_zero_iff {X : Type} (x : Domain X) : rank x = 0 ↔ esse x := by
  cases x with
  | inl a => simp [rank,esse]
  | inr i => cases i <;> simp [rank,esse]

theorem esse_not_top {X : Type} (x : Domain X) (hx : esse x) : ¬ isTop x := by
  cases x with
  | inl a => exact fun h => h
  | inr i => exact hx.elim

theorem rank_positive {X : Type} (x : Domain X) (h : ¬ esse x) : 0 < rank x := by
  cases x with
  | inl a => exact (h True.intro).elim
  | inr i => cases i <;> simp [rank]

theorem flat_sub_deep {X : Type} (x y : Domain X) (h : (flat X).R x y) : (deep X).R x y := by
  refine ⟨esse_not_top x h.1,Or.inr ?_⟩
  rw [(rank_zero_iff x).2 h.1]
  exact rank_positive y h.2

theorem deep_basis (X : Type) (a : X) : Basis (deep X) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro x h
    exact (h.2.elim h.1 (Nat.lt_irrefl (rank x)))
  · intro x y z hxy hyz
    refine ⟨hxy.1,?_⟩
    rcases hyz.2 with hz | hyz'
    · exact Or.inl hz
    · exact Or.inr (Nat.lt_trans (hxy.2.resolve_left hyz.1) hyz')
  · intro x y h; exact ⟨True.intro,True.intro⟩
  · exact ⟨Sum.inl a,True.intro⟩
  · exact ⟨Sum.inr (some 0),fun h => h⟩
  · intro y hy; exact ⟨Sum.inl a,flat_sub_deep (Sum.inl a) y ⟨True.intro,hy⟩⟩

theorem deep_root (X : Type) (a : X) (x : Domain X) : Root (deep X) x ↔ esse x := by
  constructor
  · intro h
    cases x with
    | inl b => exact True.intro
    | inr i => exact (h.2 ⟨Sum.inl a,flat_sub_deep (Sum.inl a) (Sum.inr i) ⟨True.intro,fun h => h⟩⟩).elim
  · intro h
    refine ⟨True.intro,?_⟩
    rintro ⟨y,hy⟩
    have hh := hy.2.resolve_left (esse_not_top x h)
    rw [(rank_zero_iff x).2 h] at hh
    exact Nat.not_lt_zero _ hh

theorem deep_coverage (X : Type) (a : X) : BridgeOmega (deep X) := by
  intro x hx
  cases x with
  | inl b => exact ⟨Sum.inl b,True.intro,((deep_root X a (Sum.inl b)).2 True.intro).2,Or.inl rfl⟩
  | inr i => exact ⟨Sum.inl a,True.intro,((deep_root X a (Sum.inl a)).2 True.intro).2,
      Or.inr (flat_sub_deep (Sum.inl a) (Sum.inr i) ⟨True.intro,fun h => h⟩)⟩

theorem deep_esse (X : Type) (a : X) :
    EsseBase (deep X) (@esse X) (fun x => ¬ esse x) (fun _ _ => False)
      (fun _ _ => False) (fun _ _ => False) (deep X).R := by
  refine ⟨deep_basis X a,deep_coverage X a,?_,⟨Sum.inl a,True.intro⟩,?_,?_,?_⟩
  · exact ⟨fun x h => h,fun x y z h _ => h.elim⟩
  · intro x; exact (deep_root X a x).symm
  · intro x hx; exact ⟨fun ⟨y,hy⟩ => hy,fun h => h hx⟩
  · intro x y hx hy
    refine ⟨fun h => h,fun h => h,?_⟩
    intro h
    have hh := h.2.resolve_left (esse_not_top y hy)
    rw [(rank_zero_iff x).2 hx,(rank_zero_iff y).2 hy] at hh
    exact Nat.lt_irrefl 0 hh

theorem flat_basis (X : Type) (a : X) : Basis (flat X) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro x h; exact h.2 h.1
  · intro x y z hxy hyz; exact (hxy.2 hyz.1).elim
  · intro x y h; exact ⟨True.intro,True.intro⟩
  · exact ⟨Sum.inl a,True.intro⟩
  · exact ⟨Sum.inr (some 0),fun h => h⟩
  · intro y hy; exact ⟨Sum.inl a,True.intro,hy⟩

theorem flat_root (X : Type) (a : X) (x : Domain X) : Root (flat X) x ↔ esse x := by
  constructor
  · intro h
    cases x with
    | inl b => exact True.intro
    | inr i => exact (h.2 ⟨Sum.inl a,True.intro,fun h => h⟩).elim
  · intro h; exact ⟨True.intro,fun ⟨y,hy⟩ => hy.2 h⟩

theorem flat_coverage (X : Type) (a : X) : BridgeOmega (flat X) := by
  intro x hx
  cases x with
  | inl b => exact ⟨Sum.inl b,True.intro,((flat_root X a (Sum.inl b)).2 True.intro).2,Or.inl rfl⟩
  | inr i => exact ⟨Sum.inl a,True.intro,((flat_root X a (Sum.inl a)).2 True.intro).2,Or.inr ⟨True.intro,fun h => h⟩⟩

theorem flat_old (X : Type) (a : X) :
    EsseBase (flat X) (@esse X) (fun _ => False) (fun _ _ => False)
      (fun _ _ => False) (fun _ _ => False) (fun _ _ => False) := by
  refine ⟨flat_basis X a,flat_coverage X a,?_,⟨Sum.inl a,True.intro⟩,?_,?_,?_⟩
  · exact ⟨fun x h => h,fun x y z h _ => h.elim⟩
  · intro x; exact (flat_root X a x).symm
  · intro x hx; exact ⟨fun ⟨y,hy⟩ => hy,fun h => h⟩
  · intro x y hx hy; exact ⟨fun h => h,fun h => h,fun h => h⟩

theorem flat_common (X : Type) (a : X) : Common (flat X) (@esse X) :=
  common_of_old (flat X) (@esse X) (flat_old X a) (fun _ => True.intro)
    (fun _ _ => Iff.rfl) ⟨Sum.inr (some 0),fun h => h⟩

noncomputable def move {X : Type} (a b : X) : Domain X → Domain X
  | Sum.inl x => Sum.inl (UnifiedMetaphysicsPhase3.exchange a b x)
  | Sum.inr i => Sum.inr i

theorem move_invol {X : Type} (a b : X) (x : Domain X) : move a b (move a b x) = x := by
  cases x with
  | inl c => exact congrArg Sum.inl (UnifiedMetaphysicsPhase3.exchange_involutive a b c)
  | inr i => rfl

theorem move_injective {X : Type} (a b : X) : Function.Injective (@move X a b) := by
  intro x y h
  exact (move_invol a b x).symm.trans ((congrArg (move a b) h).trans (move_invol a b y))

theorem move_esse {X : Type} (a b : X) (x : Domain X) : esse x ↔ esse (move a b x) := by
  cases x <;> exact Iff.rfl

theorem move_rank {X : Type} (a b : X) (x : Domain X) : rank (move a b x) = rank x := by
  cases x <;> rfl

theorem move_top {X : Type} (a b : X) (x : Domain X) : isTop (move a b x) ↔ isTop x := by
  cases x <;> rfl

theorem move_deep {X : Type} (a b : X) (x y : Domain X) :
    (deep X).R x y ↔ (deep X).R (move a b x) (move a b y) := by
  change (¬ isTop x ∧ (isTop y ∨ rank x < rank y)) ↔
    (¬ isTop (move a b x) ∧ (isTop (move a b y) ∨ rank (move a b x) < rank (move a b y)))
  rw [move_top,move_top,move_rank,move_rank]

def witness (X : Type) : Bool → Domain X → Domain X → Prop := simpleWitness (@esse X)

theorem move_sym (X : Type) (a b : X) : Symmetry (flat X) (@esse X) (witness X) (move a b) :=
  sym_invol (m := flat X) (E := @esse X) (H := witness X) (move a b)
    (move_invol a b) (move_esse a b) (simple_joint (@esse X) (move a b) (move_injective a b) (move_esse a b))

theorem flat_orbit (X : Type) : Orbit (flat X) (@esse X) (witness X) := by
  intro x y hx hy
  cases x with
  | inr i => exact hx.elim
  | inl a =>
    cases y with
    | inr i => exact hy.elim
    | inl b => exact ⟨move a b,move_sym X a b,congrArg Sum.inl (UnifiedMetaphysicsPhase3.exchange_left a b)⟩

theorem flat_base (X : Type) (a : X) : Base (flat X) (@esse X) (witness X) :=
  build (flat X) (@esse X) (witness X) (flat_common X a)
    (simple_sound _) (simple_total _) (simple_symmetric _) (flat_orbit X)

theorem deep_participation_sound (X : Type) : ParticipationAudit.Sound (deep X) (@esse X) (flat X).R := by
  intro x y h; exact ⟨h.1,⟨True.intro,h.2⟩,flat_sub_deep x y h⟩

theorem deep_participation_universal (X : Type) : ParticipationAudit.Universal (deep X) (@esse X) (flat X).R := by
  intro x y hx hy; exact ⟨hx,hy.2⟩

theorem deep_participation_total (X : Type) (a : X) : ParticipationAudit.Total (deep X) (@esse X) (flat X).R := by
  intro y hy; exact ⟨Sum.inl a,True.intro,hy.2⟩

theorem deep_actualization (X : Type) (a : X) :
    ThomisticAudit.ActualizationBase (deep X) (fun x => ¬ esse x) (deep X).R := by
  refine ⟨fun _ _ h => h,?_,?_⟩
  · intro x y h hy
    have hh := h.2.resolve_left (esse_not_top y hy)
    rw [(rank_zero_iff y).2 hy] at hh
    exact Nat.not_lt_zero _ hh
  · exact ⟨Sum.inl a,Sum.inr (some 0),flat_sub_deep (Sum.inl a) (Sum.inr (some 0)) ⟨True.intro,fun h => h⟩⟩

-- Only the finite nodes use the auxiliary natural-number measure.
-- The apex has rank omega in the order-theoretic sense; rank above is not its ordinal rank.
theorem finite_accessible (X : Type) (x : Domain X) : ¬ isTop x → Acc (deep X).R x := by
  refine (measure (@rank X)).wf.induction (C := fun z => ¬ isTop z → Acc (deep X).R z) x ?_
  intro z ih hz
  refine Acc.intro z ?_
  intro y hy
  exact ih y (show rank y < rank z from hy.2.resolve_left hz) hy.1

theorem deep_wellFounded (X : Type) : WellFounded (deep X).R := by
  refine ⟨?_⟩
  intro x
  exact Acc.intro x (fun y hy => finite_accessible X y hy.1)

theorem deep_no_regress (X : Type) : ¬ Extension.HasRegress (deep X) := by
  rintro ⟨f,hf⟩
  have aux : ∀ z : Domain X, ∀ g : Nat → Domain X, g 0 = z →
      (∀ n, (deep X).R (g (n+1)) (g n)) → False := by
    intro z
    refine (deep_wellFounded X).induction (C := fun x => ∀ g : Nat → Domain X, g 0 = x →
      (∀ n, (deep X).R (g (n+1)) (g n)) → False) z ?_
    intro x ih g h0 hg
    have hs : (deep X).R (g 1) x := by
      rw [← h0]
      exact hg 0
    exact ih (g 1) hs (fun n => g (n+1)) rfl (fun n => hg (n+1))
  exact aux (f 0) f rfl hf

theorem deep_indiscernible (X : Type) (x y : Domain X) (hx : esse x) (hy : esse y)
    (f : SFormula (Bool → Prop) (Option Bool)) (hf : Scoped 1 f)
    (ρ σ : Nat → Domain X) (hr : ρ 0 = x) (ht : σ 0 = y) :
    SEval (UnifiedMetaphysicsPhase2.unary (deep X) (@esse X))
      (UnifiedMetaphysicsPhase2.binary (deep X) (witness X)) ρ f ↔
    SEval (UnifiedMetaphysicsPhase2.unary (deep X) (@esse X))
      (UnifiedMetaphysicsPhase2.binary (deep X) (witness X)) σ f := by
  cases x with
  | inr i => exact hx.elim
  | inl a =>
    cases y with
    | inr i => exact hy.elim
    | inl b =>
      let s : Domain X → Domain X := move a b
      have hs : Symmetry (deep X) (@esse X) (witness X) s :=
        sym_invol (m := deep X) (E := @esse X) (H := witness X)
          s (move_invol a b) (move_esse a b)
          (simple_joint (@esse X) s (move_injective a b) (move_esse a b))
      have hu : ∀ u z, UnifiedMetaphysicsPhase2.unary (deep X) (@esse X) u z ↔
          UnifiedMetaphysicsPhase2.unary (deep X) (@esse X) u (s z) := by
        intro u z
        exact PropertyCompletenessAudit.pullback_invariant _ u z (s z) (UnifiedMetaphysicsPhase2.sym_profile hs z)
      have hb : ∀ k u v, UnifiedMetaphysicsPhase2.binary (deep X) (witness X) k u v ↔
          UnifiedMetaphysicsPhase2.binary (deep X) (witness X) k (s u) (s v) := by
        intro k u v
        cases k with
        | none => exact move_deep a b u v
        | some g => exact hs.joint g u v
      have h0 : σ 0 = s (ρ 0) := by
        rw [ht,hr]
        exact (congrArg Sum.inl (UnifiedMetaphysicsPhase3.exchange_left a b)).symm
      exact StructuralIndiscernibilityAudit.unary_orbit_indiscernible _ _ s hs.injective hs.surjective hu hb f hf ρ σ h0

def rootMap (X : Type) (x : X) : {z : Domain X // esse z} := ⟨Sum.inl x,True.intro⟩

theorem rootMap_injective (X : Type) : Function.Injective (rootMap X) := by
  intro x y h; exact Sum.inl.inj (congrArg Subtype.val h)

theorem rootMap_surjective (X : Type) : Function.Surjective (rootMap X) := by
  rintro ⟨z,hz⟩
  cases z with
  | inl x => exact ⟨x,Subtype.ext rfl⟩
  | inr i => exact hz.elim

noncomputable def rootEquiv (X : Type) : X ≃ {z : Domain X // esse z} :=
  Equiv.ofBijective (rootMap X) ⟨rootMap_injective X,rootMap_surjective X⟩

theorem single_unique : ExactlyOne (deep Unit) (@esse Unit) := by
  refine ⟨Sum.inl (),True.intro,?_⟩
  intro y hy
  cases y with
  | inl u => cases u; rfl
  | inr i => exact hy.elim

theorem twin_not_unique : ¬ ExactlyOne (deep Bool) (@esse Bool) := by
  rintro ⟨x,hx,hall⟩
  have h : (Sum.inl false : Domain Bool) = Sum.inl true := (hall (Sum.inl false) True.intro).trans (hall (Sum.inl true) True.intro).symm
  have he : false = true := Sum.inl.inj h
  cases he

theorem family_expanded (X : Type) (a : X) :
    ExpandedBase (deep X) (@esse X) (witness X) := by
  exact ⟨flat_base X a,deep_esse X a,deep_participation_sound X,
    deep_participation_universal X,deep_participation_total X a,deep_actualization X a,
    deep_wellFounded X,deep_no_regress X,deep_indiscernible X⟩

-- Every finite rank is represented, and the apex is above all finite nodes.
def point (X : Type) (a : X) : Nat → Domain X
  | 0 => Sum.inl a
  | k+1 => Sum.inr (some k)

theorem point_rank (X : Type) (a : X) (i : Nat) : rank (point X a i) = i := by
  cases i <;> rfl

theorem point_not_top (X : Type) (a : X) (i : Nat) : ¬ isTop (point X a i) := by
  cases i <;> exact fun h => h

theorem apex_is_top (X : Type) : isTop (apex X) := True.intro

theorem top_iff_apex (X : Type) (x : Domain X) : isTop x ↔ x = apex X := by
  cases x with
  | inl a => simp [isTop,apex]
  | inr i => cases i <;> simp [isTop,apex]

theorem apex_predecessor (X : Type) (x : Domain X) : (deep X).R x (apex X) ↔ x ≠ apex X := by
  constructor
  · intro h he
    exact h.1 ((top_iff_apex X x).2 he)
  · intro h
    exact ⟨fun ht => h ((top_iff_apex X x).1 ht),Or.inl (apex_is_top X)⟩

theorem apex_no_successor (X : Type) (y : Domain X) : ¬ (deep X).R (apex X) y := by
  intro h
  exact h.1 (apex_is_top X)

-- One fixed apex admits finite descending chains of every length.
open OIT.UnifiedMetaphysicsPhase6 (DescendingFrom)

def descent (X : Type) (a : X) (d : Nat) : Nat → Domain X
  | 0 => apex X
  | k+1 => point X a (d-(k+1))

theorem apex_every_descent (X : Type) (a : X) (d : Nat) : DescendingFrom (deep X) (apex X) d := by
  refine ⟨descent X a d,rfl,?_⟩
  intro i hi
  cases i with
  | zero =>
    exact ⟨point_not_top X a (d-1),Or.inl (apex_is_top X)⟩
  | succ i =>
    change ¬ isTop (point X a (d-(i+1+1))) ∧
      (isTop (point X a (d-(i+1))) ∨ rank (point X a (d-(i+1+1))) < rank (point X a (d-(i+1))))
    refine ⟨point_not_top X a _,Or.inr ?_⟩
    rw [point_rank,point_rank]
    omega

def LocalUnbounded (m : Model) (x : m.D) : Prop := ∀ d : Nat, DescendingFrom m x d

def HasLocalUnbounded (m : Model) : Prop := ∃ x, LocalUnbounded m x

theorem apex_local_unbounded (X : Type) (a : X) : LocalUnbounded (deep X) (apex X) :=
  apex_every_descent X a

theorem finite_descent_bound (X : Type) (x : Domain X) (hx : ¬ isTop x) (d : Nat)
    (h : DescendingFrom (deep X) x d) : d ≤ rank x := by
  obtain ⟨f,h0,hf⟩ := h
  have hb : ∀ i, i ≤ d → ¬ isTop (f i) ∧ rank (f i) + i ≤ rank x := by
    intro i
    induction i with
    | zero => intro _; rw [h0]; exact ⟨hx,by simp⟩
    | succ i ih =>
      intro hi
      have hp := ih (by omega)
      have hs := hf i (by omega)
      have hlt : rank (f (i+1)) < rank (f i) := hs.2.resolve_left hp.1
      exact ⟨hs.1,by omega⟩
  have hd := (hb d (Nat.le_refl d)).2
  omega

theorem finite_not_local_unbounded (X : Type) (x : Domain X) (hx : ¬ isTop x) :
    ¬ LocalUnbounded (deep X) x := by
  intro h
  have hb := finite_descent_bound X x hx (rank x+1) (h (rank x+1))
  omega

theorem local_unbounded_iff_apex (X : Type) (a : X) (x : Domain X) :
    LocalUnbounded (deep X) x ↔ x = apex X := by
  constructor
  · intro h
    classical
    by_cases ht : isTop x
    · exact (top_iff_apex X x).1 ht
    · exact (finite_not_local_unbounded X x ht h).elim
  · intro h
    rw [h]
    exact apex_local_unbounded X a

theorem apex_no_infinite_descent (X : Type) :
    ¬ ∃ f : Nat → Domain X, f 0 = apex X ∧ ∀ i, (deep X).R (f (i+1)) (f i) := by
  rintro ⟨f,_,hf⟩
  exact deep_no_regress X ⟨f,hf⟩

theorem local_unbounded_wellFounded (X : Type) (a : X) :
    HasLocalUnbounded (deep X) ∧ WellFounded (deep X).R ∧ ¬ Extension.HasRegress (deep X) :=
  ⟨⟨apex X,apex_local_unbounded X a⟩,deep_wellFounded X,deep_no_regress X⟩

theorem phase6_no_local_unbounded (X : Type) : ¬ HasLocalUnbounded (UnifiedMetaphysicsPhase6.deep X) := by
  rintro ⟨x,h⟩
  obtain ⟨n,hn⟩ := UnifiedMetaphysicsPhase6.local_bound_exists X x
  have hb := hn (n+1) (h (n+1))
  omega

-- Same ExpandedBase as Phases V and VI, with one fixed locally unbounded node.
theorem expanded_arbitrary_cardinality_local_unbounded (X : Type) (hX : Nonempty X) :
    ∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ HasLocalUnbounded m ∧ Nonempty (X ≃ {z : m.D // E z}) := by
  obtain ⟨a⟩ := hX
  exact ⟨deep X,@esse X,witness X,family_expanded X a,⟨apex X,apex_local_unbounded X a⟩,⟨rootEquiv X⟩⟩

theorem expanded_uniqueness_independent :
    (∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ HasLocalUnbounded m ∧ ExactlyOne m E) ∧
    (∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ HasLocalUnbounded m ∧ ¬ ExactlyOne m E) :=
  ⟨⟨deep Unit,@esse Unit,witness Unit,family_expanded Unit (),⟨apex Unit,apex_local_unbounded Unit ()⟩,single_unique⟩,
   ⟨deep Bool,@esse Bool,witness Bool,family_expanded Bool false,⟨apex Bool,apex_local_unbounded Bool false⟩,twin_not_unique⟩⟩

end OIT.UnifiedMetaphysicsPhase7

#print axioms OIT.UnifiedMetaphysicsPhase7.rank_zero_iff
#print axioms OIT.UnifiedMetaphysicsPhase7.esse_not_top
#print axioms OIT.UnifiedMetaphysicsPhase7.rank_positive
#print axioms OIT.UnifiedMetaphysicsPhase7.flat_sub_deep
#print axioms OIT.UnifiedMetaphysicsPhase7.deep_basis
#print axioms OIT.UnifiedMetaphysicsPhase7.deep_root
#print axioms OIT.UnifiedMetaphysicsPhase7.deep_coverage
#print axioms OIT.UnifiedMetaphysicsPhase7.deep_esse
#print axioms OIT.UnifiedMetaphysicsPhase7.flat_basis
#print axioms OIT.UnifiedMetaphysicsPhase7.flat_root
#print axioms OIT.UnifiedMetaphysicsPhase7.flat_coverage
#print axioms OIT.UnifiedMetaphysicsPhase7.flat_old
#print axioms OIT.UnifiedMetaphysicsPhase7.flat_common
#print axioms OIT.UnifiedMetaphysicsPhase7.move_invol
#print axioms OIT.UnifiedMetaphysicsPhase7.move_injective
#print axioms OIT.UnifiedMetaphysicsPhase7.move_esse
#print axioms OIT.UnifiedMetaphysicsPhase7.move_rank
#print axioms OIT.UnifiedMetaphysicsPhase7.move_top
#print axioms OIT.UnifiedMetaphysicsPhase7.move_deep
#print axioms OIT.UnifiedMetaphysicsPhase7.move_sym
#print axioms OIT.UnifiedMetaphysicsPhase7.flat_orbit
#print axioms OIT.UnifiedMetaphysicsPhase7.flat_base
#print axioms OIT.UnifiedMetaphysicsPhase7.deep_participation_sound
#print axioms OIT.UnifiedMetaphysicsPhase7.deep_participation_universal
#print axioms OIT.UnifiedMetaphysicsPhase7.deep_participation_total
#print axioms OIT.UnifiedMetaphysicsPhase7.deep_actualization
#print axioms OIT.UnifiedMetaphysicsPhase7.finite_accessible
#print axioms OIT.UnifiedMetaphysicsPhase7.deep_wellFounded
#print axioms OIT.UnifiedMetaphysicsPhase7.deep_no_regress
#print axioms OIT.UnifiedMetaphysicsPhase7.deep_indiscernible
#print axioms OIT.UnifiedMetaphysicsPhase7.rootMap_injective
#print axioms OIT.UnifiedMetaphysicsPhase7.rootMap_surjective
#print axioms OIT.UnifiedMetaphysicsPhase7.single_unique
#print axioms OIT.UnifiedMetaphysicsPhase7.twin_not_unique
#print axioms OIT.UnifiedMetaphysicsPhase7.family_expanded
#print axioms OIT.UnifiedMetaphysicsPhase7.point_rank
#print axioms OIT.UnifiedMetaphysicsPhase7.point_not_top
#print axioms OIT.UnifiedMetaphysicsPhase7.apex_is_top
#print axioms OIT.UnifiedMetaphysicsPhase7.top_iff_apex
#print axioms OIT.UnifiedMetaphysicsPhase7.apex_predecessor
#print axioms OIT.UnifiedMetaphysicsPhase7.apex_no_successor
#print axioms OIT.UnifiedMetaphysicsPhase7.apex_every_descent
#print axioms OIT.UnifiedMetaphysicsPhase7.apex_local_unbounded
#print axioms OIT.UnifiedMetaphysicsPhase7.finite_descent_bound
#print axioms OIT.UnifiedMetaphysicsPhase7.finite_not_local_unbounded
#print axioms OIT.UnifiedMetaphysicsPhase7.local_unbounded_iff_apex
#print axioms OIT.UnifiedMetaphysicsPhase7.apex_no_infinite_descent
#print axioms OIT.UnifiedMetaphysicsPhase7.local_unbounded_wellFounded
#print axioms OIT.UnifiedMetaphysicsPhase7.phase6_no_local_unbounded
#print axioms OIT.UnifiedMetaphysicsPhase7.expanded_arbitrary_cardinality_local_unbounded
#print axioms OIT.UnifiedMetaphysicsPhase7.expanded_uniqueness_independent
#print axioms OIT.UnifiedMetaphysicsPhase7.rootEquiv
#eval Lean.versionString


namespace OIT.UnifiedMetaphysicsPhase8
open OIT
open OIT.SimplicityTest (Root)
open OIT.ThomisticAudit (EsseBase ExactlyOne)
open OIT.UnifiedMetaphysicsAudit (Common UnifiedBase common_of_old)
open OIT.UnifiedMetaphysicsPhase2 (Base Orbit Symmetry simpleWitness simple_sound simple_total simple_symmetric simple_joint sym_invol build)

open OIT.UnifiedMetaphysicsPhase5 (ExpandedBase Chain)
open OIT.StructuralIndiscernibilityAudit (SFormula Scoped SEval)

/- Rank types are small well-orders, not a new object-language axiom.
   A distinguished least element represents every primitive source.
   Every other rank is represented by exactly one derived node.
   Height means the order type of the rank order, including rank zero. -/

abbrev Domain (X A : Type) (z : A) := X ⊕ {i : A // i ≠ z}

def esse {X A : Type} {z : A} : Domain X A z → Prop
  | Sum.inl _ => True
  | Sum.inr _ => False

def rank {X A : Type} (z : A) : Domain X A z → A
  | Sum.inl _ => z
  | Sum.inr i => i.val

abbrev deep (X : Type) {A : Type} [LinearOrder A] (z : A) : Model where
  D := Domain X A z
  R := fun x y => rank z x < rank z y
  sphere := fun _ => True
  marker := fun x => ¬ esse x

abbrev flat (X : Type) {A : Type} (z : A) : Model where
  D := Domain X A z
  R := fun x y => esse x ∧ ¬ esse y
  sphere := fun _ => True
  marker := fun x => ¬ esse x

variable {A : Type} [LinearOrder A] (z : A)

theorem rank_zero_iff {X : Type} (x : Domain X A z) : rank z x = z ↔ esse x := by
  cases x with
  | inl a => exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | inr i => exact ⟨fun h => i.property h, fun h => h.elim⟩

theorem rank_positive {X : Type} (hz : ∀ i : A, z ≤ i) (x : Domain X A z) (h : ¬ esse x) : z < rank z x := by
  exact lt_of_le_of_ne (hz _) (fun he => h ((rank_zero_iff z x).1 he.symm))

theorem flat_sub_deep {X : Type} (hz : ∀ i : A, z ≤ i) (x y : Domain X A z)
    (h : (flat X z).R x y) : (deep X z).R x y := by
  change rank z x < rank z y
  rw [(rank_zero_iff z x).2 h.1]
  exact rank_positive z hz y h.2

theorem deep_basis (X : Type) (a : X) (hz : ∀ i : A, z ≤ i) (p : A) (hp : z < p) : Basis (deep X z) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro x h; exact (lt_irrefl (rank z x)) h
  · intro x y w hxy hyw; exact lt_trans hxy hyw
  · intro x y h; exact ⟨True.intro,True.intro⟩
  · exact ⟨Sum.inl a,True.intro⟩
  · exact ⟨Sum.inr ⟨p,ne_of_gt hp⟩,fun h => h⟩
  · intro y hy; exact ⟨Sum.inl a,flat_sub_deep z hz (Sum.inl a) y ⟨True.intro,hy⟩⟩

theorem deep_root (X : Type) (a : X) (hz : ∀ i : A, z ≤ i) (x : Domain X A z) : Root (deep X z) x ↔ esse x := by
  constructor
  · intro h
    cases x with
    | inl b => exact True.intro
    | inr i => exact (h.2 ⟨Sum.inl a,flat_sub_deep z hz (Sum.inl a) (Sum.inr i) ⟨True.intro,fun h => h⟩⟩).elim
  · intro h
    refine ⟨True.intro,?_⟩
    rintro ⟨y,hy⟩
    change rank z y < rank z x at hy
    rw [(rank_zero_iff z x).2 h] at hy
    exact (not_lt_of_ge (hz _)) hy

theorem deep_coverage (X : Type) (a : X) (hz : ∀ i : A, z ≤ i) : BridgeOmega (deep X z) := by
  intro x hx
  cases x with
  | inl b => exact ⟨Sum.inl b,True.intro,((deep_root z X a hz (Sum.inl b)).2 True.intro).2,Or.inl rfl⟩
  | inr i => exact ⟨Sum.inl a,True.intro,((deep_root z X a hz (Sum.inl a)).2 True.intro).2,
      Or.inr (flat_sub_deep z hz (Sum.inl a) (Sum.inr i) ⟨True.intro,fun h => h⟩)⟩

theorem deep_esse (X : Type) (a : X) (hz : ∀ i : A, z ≤ i) (p : A) (hp : z < p) :
    EsseBase (deep X z) (@esse X A z) (fun x => ¬ esse x) (fun _ _ => False)
      (fun _ _ => False) (fun _ _ => False) (deep X z).R := by
  refine ⟨deep_basis z X a hz p hp,deep_coverage z X a hz,?_,⟨Sum.inl a,True.intro⟩,?_,?_,?_⟩
  · exact ⟨fun x h => h,fun x y w h _ => h.elim⟩
  · intro x; exact (deep_root z X a hz x).symm
  · intro x hx; exact ⟨fun ⟨y,hy⟩ => hy,fun h => h hx⟩
  · intro x y hx hy
    refine ⟨fun h => h,fun h => h,?_⟩
    intro h
    change rank z x < rank z y at h
    rw [(rank_zero_iff z x).2 hx,(rank_zero_iff z y).2 hy] at h
    exact (lt_irrefl z) h

theorem flat_basis (X : Type) (a : X) (p : A) (hp : z < p) : Basis (flat X z) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro x h; exact h.2 h.1
  · intro x y z hxy hyz; exact (hxy.2 hyz.1).elim
  · intro x y h; exact ⟨True.intro,True.intro⟩
  · exact ⟨Sum.inl a,True.intro⟩
  · exact ⟨Sum.inr ⟨p,ne_of_gt hp⟩,fun h => h⟩
  · intro y hy; exact ⟨Sum.inl a,True.intro,hy⟩

theorem flat_root (X : Type) (a : X) (x : Domain X A z) : Root (flat X z) x ↔ esse x := by
  constructor
  · intro h
    cases x with
    | inl b => exact True.intro
    | inr i => exact (h.2 ⟨Sum.inl a,True.intro,fun h => h⟩).elim
  · intro h; exact ⟨True.intro,fun ⟨y,hy⟩ => hy.2 h⟩

theorem flat_coverage (X : Type) (a : X) : BridgeOmega (flat X z) := by
  intro x hx
  cases x with
  | inl b => exact ⟨Sum.inl b,True.intro,((flat_root z X a (Sum.inl b)).2 True.intro).2,Or.inl rfl⟩
  | inr i => exact ⟨Sum.inl a,True.intro,((flat_root z X a (Sum.inl a)).2 True.intro).2,Or.inr ⟨True.intro,fun h => h⟩⟩

theorem flat_old (X : Type) (a : X) (p : A) (hp : z < p) :
    EsseBase (flat X z) (@esse X A z) (fun _ => False) (fun _ _ => False)
      (fun _ _ => False) (fun _ _ => False) (fun _ _ => False) := by
  refine ⟨flat_basis z X a p hp,flat_coverage z X a,?_,⟨Sum.inl a,True.intro⟩,?_,?_,?_⟩
  · exact ⟨fun x h => h,fun x y z h _ => h.elim⟩
  · intro x; exact (flat_root z X a x).symm
  · intro x hx; exact ⟨fun ⟨y,hy⟩ => hy,fun h => h⟩
  · intro x y hx hy; exact ⟨fun h => h,fun h => h,fun h => h⟩

theorem flat_common (X : Type) (a : X) (p : A) (hp : z < p) : Common (flat X z) (@esse X A z) :=
  common_of_old (flat X z) (@esse X A z) (flat_old z X a p hp) (fun _ => True.intro)
    (fun _ _ => Iff.rfl) ⟨Sum.inr ⟨p,ne_of_gt hp⟩,fun h => h⟩

noncomputable def move {X : Type} (a b : X) : Domain X A z → Domain X A z
  | Sum.inl x => Sum.inl (UnifiedMetaphysicsPhase3.exchange a b x)
  | Sum.inr i => Sum.inr i

theorem move_invol {X : Type} (a b : X) (x : Domain X A z) : move z a b (move z a b x) = x := by
  cases x with
  | inl c => exact congrArg Sum.inl (UnifiedMetaphysicsPhase3.exchange_involutive a b c)
  | inr i => rfl

theorem move_injective {X : Type} (a b : X) : Function.Injective (move z a b : Domain X A z → Domain X A z) := by
  intro x y h
  exact (move_invol z a b x).symm.trans ((congrArg (move z a b) h).trans (move_invol z a b y))

theorem move_esse {X : Type} (a b : X) (x : Domain X A z) : esse x ↔ esse (move z a b x) := by
  cases x <;> exact Iff.rfl

theorem move_rank {X : Type} (a b : X) (x : Domain X A z) : rank z (move z a b x) = rank z x := by
  cases x <;> rfl

theorem move_deep {X : Type} (a b : X) (x y : Domain X A z) :
    (deep X z).R x y ↔ (deep X z).R (move z a b x) (move z a b y) := by
  change (rank z x < rank z y) ↔ (rank z (move z a b x) < rank z (move z a b y))
  rw [move_rank,move_rank]

def witness (X : Type) : Bool → Domain X A z → Domain X A z → Prop := simpleWitness (@esse X A z)

theorem move_sym (X : Type) (a b : X) : Symmetry (flat X z) (@esse X A z) (witness z X) (move z a b) :=
  sym_invol (m := flat X z) (E := @esse X A z) (H := witness z X) (move z a b)
    (move_invol z a b) (move_esse z a b) (simple_joint (@esse X A z) (move z a b) (move_injective z a b) (move_esse z a b))

theorem flat_orbit (X : Type) : Orbit (flat X z) (@esse X A z) (witness z X) := by
  intro x y hx hy
  cases x with
  | inr i => exact hx.elim
  | inl a =>
    cases y with
    | inr i => exact hy.elim
    | inl b => exact ⟨move z a b,move_sym z X a b,congrArg Sum.inl (UnifiedMetaphysicsPhase3.exchange_left a b)⟩

theorem flat_base (X : Type) (a : X) (p : A) (hp : z < p) : Base (flat X z) (@esse X A z) (witness z X) :=
  build (flat X z) (@esse X A z) (witness z X) (flat_common z X a p hp)
    (simple_sound _) (simple_total _) (simple_symmetric _) (flat_orbit z X)

theorem deep_participation_sound (X : Type) (hz : ∀ i : A, z ≤ i) : ParticipationAudit.Sound (deep X z) (@esse X A z) (flat X z).R := by
  intro x y h; exact ⟨h.1,⟨True.intro,h.2⟩,flat_sub_deep z hz x y h⟩

theorem deep_participation_universal (X : Type) : ParticipationAudit.Universal (deep X z) (@esse X A z) (flat X z).R := by
  intro x y hx hy; exact ⟨hx,hy.2⟩

theorem deep_participation_total (X : Type) (a : X) : ParticipationAudit.Total (deep X z) (@esse X A z) (flat X z).R := by
  intro y hy; exact ⟨Sum.inl a,True.intro,hy.2⟩

theorem deep_actualization (X : Type) (a : X) (hz : ∀ i : A, z ≤ i) (p : A) (hp : z < p) :
    ThomisticAudit.ActualizationBase (deep X z) (fun x => ¬ esse x) (deep X z).R := by
  refine ⟨fun _ _ h => h,?_,?_⟩
  · intro x y h hy
    change rank z x < rank z y at h
    rw [(rank_zero_iff z y).2 hy] at h
    exact (not_lt_of_ge (hz _)) h
  · exact ⟨Sum.inl a,Sum.inr ⟨p,ne_of_gt hp⟩,
      flat_sub_deep z hz (Sum.inl a) (Sum.inr ⟨p,ne_of_gt hp⟩) ⟨True.intro,fun h => h⟩⟩

-- Pull back the well-founded order along rank, without assuming finite height.
theorem deep_wellFounded (X : Type) (hw : WellFounded ((· < ·) : A → A → Prop)) : WellFounded (deep X z).R := by
  have h : ∀ i : A, ∀ x : Domain X A z, rank z x = i → Acc (deep X z).R x := by
    intro i
    refine hw.induction (C := fun j => ∀ x : Domain X A z, rank z x = j → Acc (deep X z).R x) i ?_
    intro j ih x hx
    refine Acc.intro x ?_
    intro y hy
    have hlt : rank z y < j := by
      change rank z y < rank z x at hy
      simpa only [hx] using hy
    exact ih (rank z y) hlt y rfl
  exact ⟨fun x => h (rank z x) x rfl⟩

theorem deep_no_regress (X : Type) (hw : WellFounded ((· < ·) : A → A → Prop)) : ¬ Extension.HasRegress (deep X z) := by
  rintro ⟨f,hf⟩
  have aux : ∀ w : Domain X A z, ∀ g : Nat → Domain X A z, g 0 = w →
      (∀ n, (deep X z).R (g (n+1)) (g n)) → False := by
    intro w
    refine (deep_wellFounded z X hw).induction (C := fun x => ∀ g : Nat → Domain X A z, g 0 = x →
      (∀ n, (deep X z).R (g (n+1)) (g n)) → False) w ?_
    intro x ih g h0 hg
    have hs : (deep X z).R (g 1) x := by
      rw [← h0]
      exact hg 0
    exact ih (g 1) hs (fun n => g (n+1)) rfl (fun n => hg (n+1))
  exact aux (f 0) f rfl hf

theorem deep_indiscernible (X : Type) (x y : Domain X A z) (hx : esse x) (hy : esse y)
    (f : SFormula (Bool → Prop) (Option Bool)) (hf : Scoped 1 f)
    (ρ σ : Nat → Domain X A z) (hr : ρ 0 = x) (ht : σ 0 = y) :
    SEval (UnifiedMetaphysicsPhase2.unary (deep X z) (@esse X A z))
      (UnifiedMetaphysicsPhase2.binary (deep X z) (witness z X)) ρ f ↔
    SEval (UnifiedMetaphysicsPhase2.unary (deep X z) (@esse X A z))
      (UnifiedMetaphysicsPhase2.binary (deep X z) (witness z X)) σ f := by
  cases x with
  | inr i => exact hx.elim
  | inl a =>
    cases y with
    | inr i => exact hy.elim
    | inl b =>
      let s : Domain X A z → Domain X A z := move z a b
      have hs : Symmetry (deep X z) (@esse X A z) (witness z X) s :=
        sym_invol (m := deep X z) (E := @esse X A z) (H := witness z X)
          s (move_invol z a b) (move_esse z a b)
          (simple_joint (@esse X A z) s (move_injective z a b) (move_esse z a b))
      have hu : ∀ u w, UnifiedMetaphysicsPhase2.unary (deep X z) (@esse X A z) u w ↔
          UnifiedMetaphysicsPhase2.unary (deep X z) (@esse X A z) u (s w) := by
        intro u w
        exact PropertyCompletenessAudit.pullback_invariant _ u w (s w) (UnifiedMetaphysicsPhase2.sym_profile hs w)
      have hb : ∀ k u v, UnifiedMetaphysicsPhase2.binary (deep X z) (witness z X) k u v ↔
          UnifiedMetaphysicsPhase2.binary (deep X z) (witness z X) k (s u) (s v) := by
        intro k u v
        cases k with
        | none => exact move_deep z a b u v
        | some g => exact hs.joint g u v
      have h0 : σ 0 = s (ρ 0) := by
        rw [ht,hr]
        exact (congrArg Sum.inl (UnifiedMetaphysicsPhase3.exchange_left a b)).symm
      exact StructuralIndiscernibilityAudit.unary_orbit_indiscernible _ _ s hs.injective hs.surjective hu hb f hf ρ σ h0

def rootMap (X : Type) (x : X) : {w : Domain X A z // esse w} := ⟨Sum.inl x,True.intro⟩

theorem rootMap_injective (X : Type) : Function.Injective (rootMap z X) := by
  intro x y h; exact Sum.inl.inj (congrArg Subtype.val h)

theorem rootMap_surjective (X : Type) : Function.Surjective (rootMap z X) := by
  rintro ⟨z,hz⟩
  cases z with
  | inl x => exact ⟨x,Subtype.ext rfl⟩
  | inr i => exact hz.elim

noncomputable def rootEquiv (X : Type) : X ≃ {w : Domain X A z // esse w} :=
  Equiv.ofBijective (rootMap z X) ⟨rootMap_injective z X,rootMap_surjective z X⟩

theorem single_unique : ExactlyOne (deep Unit z) (@esse Unit A z) := by
  refine ⟨Sum.inl (),True.intro,?_⟩
  intro y hy
  cases y with
  | inl u => cases u; rfl
  | inr i => exact hy.elim

theorem twin_not_unique : ¬ ExactlyOne (deep Bool z) (@esse Bool A z) := by
  rintro ⟨x,hx,hall⟩
  have h : (Sum.inl false : Domain Bool A z) = Sum.inl true := (hall (Sum.inl false) True.intro).trans (hall (Sum.inl true) True.intro).symm
  have he : false = true := Sum.inl.inj h
  cases he

theorem family_expanded (X : Type) (a : X) (hz : ∀ i : A, z ≤ i) (p : A) (hp : z < p) (hw : WellFounded ((· < ·) : A → A → Prop)) :
    ExpandedBase (deep X z) (@esse X A z) (witness z X) := by
  exact ⟨flat_base z X a p hp,deep_esse z X a hz p hp,deep_participation_sound z X hz,
    deep_participation_universal z X,deep_participation_total z X a,deep_actualization z X a hz p hp,
    deep_wellFounded z X hw,deep_no_regress z X hw,deep_indiscernible z X⟩

-- Exact realization of the supplied rank order, rather than a mere bound.
noncomputable def point (X : Type) (a : X) (i : A) : Domain X A z := by
  classical
  exact if h : i = z then Sum.inl a else Sum.inr ⟨i,h⟩

theorem point_rank (X : Type) (a : X) (i : A) : rank z (point z X a i) = i := by
  classical
  by_cases h : i = z
  · subst i; simp [point,rank]
  · simp [point,h,rank]

theorem rank_surjective (X : Type) (a : X) : Function.Surjective (rank z : Domain X A z → A) :=
  fun i => ⟨point z X a i,point_rank z X a i⟩

theorem point_order (X : Type) (a : X) (i j : A) :
    (deep X z).R (point z X a i) (point z X a j) ↔ i < j := by
  change (rank z (point z X a i) < rank z (point z X a j)) ↔ i < j
  rw [point_rank,point_rank]

theorem rank_same_iff_predecessors (X : Type) (x y : Domain X A z) :
    rank z x = rank z y ↔ ∀ w : Domain X A z, (deep X z).R w x ↔ (deep X z).R w y := by
  constructor
  · intro h w
    change (rank z w < rank z x) ↔ rank z w < rank z y
    rw [h]
  · intro h
    rcases lt_trichotomy (rank z x) (rank z y) with hlt | he | hgt
    · exact ((lt_irrefl (rank z x)) ((h x).2 hlt)).elim
    · exact he
    · exact ((lt_irrefl (rank z y)) ((h y).1 hgt)).elim

theorem rank_nonzero_injective (X : Type) (x y : Domain X A z)
    (hx : ¬ esse x) (hy : ¬ esse y) (h : rank z x = rank z y) : x = y := by
  cases x with
  | inl a => exact (hx True.intro).elim
  | inr i =>
    cases y with
    | inl b => exact (hy True.intro).elim
    | inr j => exact congrArg Sum.inr (Subtype.ext h)

-- This predicate gives the rank quotient exactly the order type of A:
-- rank is onto; the relation is precisely strict comparison of ranks.
def ExactRankOrder (m : Model) (E : m.D → Prop) (A : Type) [LinearOrder A] (z : A) : Prop :=
  ∃ r : m.D → A, Function.Surjective r ∧
    (∀ x, E x ↔ r x = z) ∧
    (∀ x y, m.R x y ↔ r x < r y) ∧
    (∀ x y, ¬ E x → ¬ E y → r x = r y → x = y)

theorem exact_rank_order (X : Type) (a : X) : ExactRankOrder (deep X z) (@esse X A z) A z :=
  ⟨rank z,rank_surjective z X a,fun x => (rank_zero_iff z x).symm,
    fun _ _ => Iff.rfl,rank_nonzero_injective z X⟩

-- Every nontrivial small well-order with a least rank is admitted,
-- simultaneously with every nonempty small type of primitive sources.
theorem expanded_arbitrary_cardinality_ordinal_height (X : Type) (hX : Nonempty X)
    (hz : ∀ i : A, z ≤ i) (p : A) (hp : z < p) (hw : WellFounded ((· < ·) : A → A → Prop)) :
    ∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ ExactRankOrder m E A z ∧ Nonempty (X ≃ {x : m.D // E x}) := by
  obtain ⟨a⟩ := hX
  exact ⟨deep X z,@esse X A z,witness z X,family_expanded z X a hz p hp hw,
    exact_rank_order z X a,⟨rootEquiv z X⟩⟩

theorem expanded_uniqueness_independent_at_each_height
    (hz : ∀ i : A, z ≤ i) (p : A) (hp : z < p) (hw : WellFounded ((· < ·) : A → A → Prop)) :
    (∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ ExactRankOrder m E A z ∧ ExactlyOne m E) ∧
    (∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ ExactRankOrder m E A z ∧ ¬ ExactlyOne m E) :=
  ⟨⟨deep Unit z,@esse Unit A z,witness z Unit,family_expanded z Unit () hz p hp hw,
      exact_rank_order z Unit (),single_unique z⟩,
   ⟨deep Bool z,@esse Bool A z,witness z Bool,family_expanded z Bool false hz p hp hw,
      exact_rank_order z Bool false,twin_not_unique z⟩⟩

end OIT.UnifiedMetaphysicsPhase8

#print axioms OIT.UnifiedMetaphysicsPhase8.rank_zero_iff
#print axioms OIT.UnifiedMetaphysicsPhase8.rank_positive
#print axioms OIT.UnifiedMetaphysicsPhase8.flat_sub_deep
#print axioms OIT.UnifiedMetaphysicsPhase8.deep_basis
#print axioms OIT.UnifiedMetaphysicsPhase8.deep_root
#print axioms OIT.UnifiedMetaphysicsPhase8.deep_coverage
#print axioms OIT.UnifiedMetaphysicsPhase8.deep_esse
#print axioms OIT.UnifiedMetaphysicsPhase8.flat_basis
#print axioms OIT.UnifiedMetaphysicsPhase8.flat_root
#print axioms OIT.UnifiedMetaphysicsPhase8.flat_coverage
#print axioms OIT.UnifiedMetaphysicsPhase8.flat_old
#print axioms OIT.UnifiedMetaphysicsPhase8.flat_common
#print axioms OIT.UnifiedMetaphysicsPhase8.move_invol
#print axioms OIT.UnifiedMetaphysicsPhase8.move_injective
#print axioms OIT.UnifiedMetaphysicsPhase8.move_esse
#print axioms OIT.UnifiedMetaphysicsPhase8.move_rank
#print axioms OIT.UnifiedMetaphysicsPhase8.move_deep
#print axioms OIT.UnifiedMetaphysicsPhase8.move_sym
#print axioms OIT.UnifiedMetaphysicsPhase8.flat_orbit
#print axioms OIT.UnifiedMetaphysicsPhase8.flat_base
#print axioms OIT.UnifiedMetaphysicsPhase8.deep_participation_sound
#print axioms OIT.UnifiedMetaphysicsPhase8.deep_participation_universal
#print axioms OIT.UnifiedMetaphysicsPhase8.deep_participation_total
#print axioms OIT.UnifiedMetaphysicsPhase8.deep_actualization
#print axioms OIT.UnifiedMetaphysicsPhase8.deep_wellFounded
#print axioms OIT.UnifiedMetaphysicsPhase8.deep_no_regress
#print axioms OIT.UnifiedMetaphysicsPhase8.deep_indiscernible
#print axioms OIT.UnifiedMetaphysicsPhase8.rootMap_injective
#print axioms OIT.UnifiedMetaphysicsPhase8.rootMap_surjective
#print axioms OIT.UnifiedMetaphysicsPhase8.rootEquiv
#print axioms OIT.UnifiedMetaphysicsPhase8.single_unique
#print axioms OIT.UnifiedMetaphysicsPhase8.twin_not_unique
#print axioms OIT.UnifiedMetaphysicsPhase8.family_expanded
#print axioms OIT.UnifiedMetaphysicsPhase8.point_rank
#print axioms OIT.UnifiedMetaphysicsPhase8.rank_surjective
#print axioms OIT.UnifiedMetaphysicsPhase8.point_order
#print axioms OIT.UnifiedMetaphysicsPhase8.rank_same_iff_predecessors
#print axioms OIT.UnifiedMetaphysicsPhase8.rank_nonzero_injective
#print axioms OIT.UnifiedMetaphysicsPhase8.exact_rank_order
#print axioms OIT.UnifiedMetaphysicsPhase8.expanded_arbitrary_cardinality_ordinal_height
#print axioms OIT.UnifiedMetaphysicsPhase8.expanded_uniqueness_independent_at_each_height
#eval Lean.versionString


namespace OIT.UnifiedMetaphysicsPhase9
open OIT
open OIT.SimplicityTest (Root)
open OIT.ThomisticAudit (EsseBase ExactlyOne)
open OIT.UnifiedMetaphysicsAudit (Common UnifiedBase common_of_old)
open OIT.UnifiedMetaphysicsPhase2 (Base Orbit Symmetry simpleWitness simple_sound simple_total simple_symmetric simple_joint sym_invol build)

open OIT.UnifiedMetaphysicsPhase5 (ExpandedBase Chain)
open OIT.StructuralIndiscernibilityAudit (SFormula Scoped SEval)

/- Rank types are small well-founded partial orders, not a new object-language axiom.
   A distinguished least element represents every primitive source.
   Every other rank is represented by exactly one derived node.
   The supplied partial order is realized exactly, including its least rank. -/

abbrev Domain (X A : Type) (z : A) := X ⊕ {i : A // i ≠ z}

def esse {X A : Type} {z : A} : Domain X A z → Prop
  | Sum.inl _ => True
  | Sum.inr _ => False

def rank {X A : Type} (z : A) : Domain X A z → A
  | Sum.inl _ => z
  | Sum.inr i => i.val

abbrev deep (X : Type) {A : Type} [PartialOrder A] (z : A) : Model where
  D := Domain X A z
  R := fun x y => rank z x < rank z y
  sphere := fun _ => True
  marker := fun x => ¬ esse x

abbrev flat (X : Type) {A : Type} (z : A) : Model where
  D := Domain X A z
  R := fun x y => esse x ∧ ¬ esse y
  sphere := fun _ => True
  marker := fun x => ¬ esse x

variable {A : Type} [PartialOrder A] (z : A)

theorem rank_zero_iff {X : Type} (x : Domain X A z) : rank z x = z ↔ esse x := by
  cases x with
  | inl a => exact ⟨fun _ => True.intro, fun _ => rfl⟩
  | inr i => exact ⟨fun h => i.property h, fun h => h.elim⟩

theorem rank_positive {X : Type} (hz : ∀ i : A, z ≤ i) (x : Domain X A z) (h : ¬ esse x) : z < rank z x := by
  exact lt_of_le_of_ne (hz _) (fun he => h ((rank_zero_iff z x).1 he.symm))

theorem flat_sub_deep {X : Type} (hz : ∀ i : A, z ≤ i) (x y : Domain X A z)
    (h : (flat X z).R x y) : (deep X z).R x y := by
  change rank z x < rank z y
  rw [(rank_zero_iff z x).2 h.1]
  exact rank_positive z hz y h.2

theorem deep_basis (X : Type) (a : X) (hz : ∀ i : A, z ≤ i) (p : A) (hp : z < p) : Basis (deep X z) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro x h; exact (lt_irrefl (rank z x)) h
  · intro x y w hxy hyw; exact lt_trans hxy hyw
  · intro x y h; exact ⟨True.intro,True.intro⟩
  · exact ⟨Sum.inl a,True.intro⟩
  · exact ⟨Sum.inr ⟨p,ne_of_gt hp⟩,fun h => h⟩
  · intro y hy; exact ⟨Sum.inl a,flat_sub_deep z hz (Sum.inl a) y ⟨True.intro,hy⟩⟩

theorem deep_root (X : Type) (a : X) (hz : ∀ i : A, z ≤ i) (x : Domain X A z) : Root (deep X z) x ↔ esse x := by
  constructor
  · intro h
    cases x with
    | inl b => exact True.intro
    | inr i => exact (h.2 ⟨Sum.inl a,flat_sub_deep z hz (Sum.inl a) (Sum.inr i) ⟨True.intro,fun h => h⟩⟩).elim
  · intro h
    refine ⟨True.intro,?_⟩
    rintro ⟨y,hy⟩
    change rank z y < rank z x at hy
    rw [(rank_zero_iff z x).2 h] at hy
    exact (not_lt_of_ge (hz _)) hy

theorem deep_coverage (X : Type) (a : X) (hz : ∀ i : A, z ≤ i) : BridgeOmega (deep X z) := by
  intro x hx
  cases x with
  | inl b => exact ⟨Sum.inl b,True.intro,((deep_root z X a hz (Sum.inl b)).2 True.intro).2,Or.inl rfl⟩
  | inr i => exact ⟨Sum.inl a,True.intro,((deep_root z X a hz (Sum.inl a)).2 True.intro).2,
      Or.inr (flat_sub_deep z hz (Sum.inl a) (Sum.inr i) ⟨True.intro,fun h => h⟩)⟩

theorem deep_esse (X : Type) (a : X) (hz : ∀ i : A, z ≤ i) (p : A) (hp : z < p) :
    EsseBase (deep X z) (@esse X A z) (fun x => ¬ esse x) (fun _ _ => False)
      (fun _ _ => False) (fun _ _ => False) (deep X z).R := by
  refine ⟨deep_basis z X a hz p hp,deep_coverage z X a hz,?_,⟨Sum.inl a,True.intro⟩,?_,?_,?_⟩
  · exact ⟨fun x h => h,fun x y w h _ => h.elim⟩
  · intro x; exact (deep_root z X a hz x).symm
  · intro x hx; exact ⟨fun ⟨y,hy⟩ => hy,fun h => h hx⟩
  · intro x y hx hy
    refine ⟨fun h => h,fun h => h,?_⟩
    intro h
    change rank z x < rank z y at h
    rw [(rank_zero_iff z x).2 hx,(rank_zero_iff z y).2 hy] at h
    exact (lt_irrefl z) h

theorem flat_basis (X : Type) (a : X) (p : A) (hp : z < p) : Basis (flat X z) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro x h; exact h.2 h.1
  · intro x y z hxy hyz; exact (hxy.2 hyz.1).elim
  · intro x y h; exact ⟨True.intro,True.intro⟩
  · exact ⟨Sum.inl a,True.intro⟩
  · exact ⟨Sum.inr ⟨p,ne_of_gt hp⟩,fun h => h⟩
  · intro y hy; exact ⟨Sum.inl a,True.intro,hy⟩

theorem flat_root (X : Type) (a : X) (x : Domain X A z) : Root (flat X z) x ↔ esse x := by
  constructor
  · intro h
    cases x with
    | inl b => exact True.intro
    | inr i => exact (h.2 ⟨Sum.inl a,True.intro,fun h => h⟩).elim
  · intro h; exact ⟨True.intro,fun ⟨y,hy⟩ => hy.2 h⟩

theorem flat_coverage (X : Type) (a : X) : BridgeOmega (flat X z) := by
  intro x hx
  cases x with
  | inl b => exact ⟨Sum.inl b,True.intro,((flat_root z X a (Sum.inl b)).2 True.intro).2,Or.inl rfl⟩
  | inr i => exact ⟨Sum.inl a,True.intro,((flat_root z X a (Sum.inl a)).2 True.intro).2,Or.inr ⟨True.intro,fun h => h⟩⟩

theorem flat_old (X : Type) (a : X) (p : A) (hp : z < p) :
    EsseBase (flat X z) (@esse X A z) (fun _ => False) (fun _ _ => False)
      (fun _ _ => False) (fun _ _ => False) (fun _ _ => False) := by
  refine ⟨flat_basis z X a p hp,flat_coverage z X a,?_,⟨Sum.inl a,True.intro⟩,?_,?_,?_⟩
  · exact ⟨fun x h => h,fun x y z h _ => h.elim⟩
  · intro x; exact (flat_root z X a x).symm
  · intro x hx; exact ⟨fun ⟨y,hy⟩ => hy,fun h => h⟩
  · intro x y hx hy; exact ⟨fun h => h,fun h => h,fun h => h⟩

theorem flat_common (X : Type) (a : X) (p : A) (hp : z < p) : Common (flat X z) (@esse X A z) :=
  common_of_old (flat X z) (@esse X A z) (flat_old z X a p hp) (fun _ => True.intro)
    (fun _ _ => Iff.rfl) ⟨Sum.inr ⟨p,ne_of_gt hp⟩,fun h => h⟩

noncomputable def move {X : Type} (a b : X) : Domain X A z → Domain X A z
  | Sum.inl x => Sum.inl (UnifiedMetaphysicsPhase3.exchange a b x)
  | Sum.inr i => Sum.inr i

theorem move_invol {X : Type} (a b : X) (x : Domain X A z) : move z a b (move z a b x) = x := by
  cases x with
  | inl c => exact congrArg Sum.inl (UnifiedMetaphysicsPhase3.exchange_involutive a b c)
  | inr i => rfl

theorem move_injective {X : Type} (a b : X) : Function.Injective (move z a b : Domain X A z → Domain X A z) := by
  intro x y h
  exact (move_invol z a b x).symm.trans ((congrArg (move z a b) h).trans (move_invol z a b y))

theorem move_esse {X : Type} (a b : X) (x : Domain X A z) : esse x ↔ esse (move z a b x) := by
  cases x <;> exact Iff.rfl

theorem move_rank {X : Type} (a b : X) (x : Domain X A z) : rank z (move z a b x) = rank z x := by
  cases x <;> rfl

theorem move_deep {X : Type} (a b : X) (x y : Domain X A z) :
    (deep X z).R x y ↔ (deep X z).R (move z a b x) (move z a b y) := by
  change (rank z x < rank z y) ↔ (rank z (move z a b x) < rank z (move z a b y))
  rw [move_rank,move_rank]

def witness (X : Type) : Bool → Domain X A z → Domain X A z → Prop := simpleWitness (@esse X A z)

theorem move_sym (X : Type) (a b : X) : Symmetry (flat X z) (@esse X A z) (witness z X) (move z a b) :=
  sym_invol (m := flat X z) (E := @esse X A z) (H := witness z X) (move z a b)
    (move_invol z a b) (move_esse z a b) (simple_joint (@esse X A z) (move z a b) (move_injective z a b) (move_esse z a b))

theorem flat_orbit (X : Type) : Orbit (flat X z) (@esse X A z) (witness z X) := by
  intro x y hx hy
  cases x with
  | inr i => exact hx.elim
  | inl a =>
    cases y with
    | inr i => exact hy.elim
    | inl b => exact ⟨move z a b,move_sym z X a b,congrArg Sum.inl (UnifiedMetaphysicsPhase3.exchange_left a b)⟩

theorem flat_base (X : Type) (a : X) (p : A) (hp : z < p) : Base (flat X z) (@esse X A z) (witness z X) :=
  build (flat X z) (@esse X A z) (witness z X) (flat_common z X a p hp)
    (simple_sound _) (simple_total _) (simple_symmetric _) (flat_orbit z X)

theorem deep_participation_sound (X : Type) (hz : ∀ i : A, z ≤ i) : ParticipationAudit.Sound (deep X z) (@esse X A z) (flat X z).R := by
  intro x y h; exact ⟨h.1,⟨True.intro,h.2⟩,flat_sub_deep z hz x y h⟩

theorem deep_participation_universal (X : Type) : ParticipationAudit.Universal (deep X z) (@esse X A z) (flat X z).R := by
  intro x y hx hy; exact ⟨hx,hy.2⟩

theorem deep_participation_total (X : Type) (a : X) : ParticipationAudit.Total (deep X z) (@esse X A z) (flat X z).R := by
  intro y hy; exact ⟨Sum.inl a,True.intro,hy.2⟩

theorem deep_actualization (X : Type) (a : X) (hz : ∀ i : A, z ≤ i) (p : A) (hp : z < p) :
    ThomisticAudit.ActualizationBase (deep X z) (fun x => ¬ esse x) (deep X z).R := by
  refine ⟨fun _ _ h => h,?_,?_⟩
  · intro x y h hy
    change rank z x < rank z y at h
    rw [(rank_zero_iff z y).2 hy] at h
    exact (not_lt_of_ge (hz _)) h
  · exact ⟨Sum.inl a,Sum.inr ⟨p,ne_of_gt hp⟩,
      flat_sub_deep z hz (Sum.inl a) (Sum.inr ⟨p,ne_of_gt hp⟩) ⟨True.intro,fun h => h⟩⟩

-- Pull back the well-founded order along rank, without assuming finite height.
theorem deep_wellFounded (X : Type) (hw : WellFounded ((· < ·) : A → A → Prop)) : WellFounded (deep X z).R := by
  have h : ∀ i : A, ∀ x : Domain X A z, rank z x = i → Acc (deep X z).R x := by
    intro i
    refine hw.induction (C := fun j => ∀ x : Domain X A z, rank z x = j → Acc (deep X z).R x) i ?_
    intro j ih x hx
    refine Acc.intro x ?_
    intro y hy
    have hlt : rank z y < j := by
      change rank z y < rank z x at hy
      simpa only [hx] using hy
    exact ih (rank z y) hlt y rfl
  exact ⟨fun x => h (rank z x) x rfl⟩

theorem deep_no_regress (X : Type) (hw : WellFounded ((· < ·) : A → A → Prop)) : ¬ Extension.HasRegress (deep X z) := by
  rintro ⟨f,hf⟩
  have aux : ∀ w : Domain X A z, ∀ g : Nat → Domain X A z, g 0 = w →
      (∀ n, (deep X z).R (g (n+1)) (g n)) → False := by
    intro w
    refine (deep_wellFounded z X hw).induction (C := fun x => ∀ g : Nat → Domain X A z, g 0 = x →
      (∀ n, (deep X z).R (g (n+1)) (g n)) → False) w ?_
    intro x ih g h0 hg
    have hs : (deep X z).R (g 1) x := by
      rw [← h0]
      exact hg 0
    exact ih (g 1) hs (fun n => g (n+1)) rfl (fun n => hg (n+1))
  exact aux (f 0) f rfl hf

theorem deep_indiscernible (X : Type) (x y : Domain X A z) (hx : esse x) (hy : esse y)
    (f : SFormula (Bool → Prop) (Option Bool)) (hf : Scoped 1 f)
    (ρ σ : Nat → Domain X A z) (hr : ρ 0 = x) (ht : σ 0 = y) :
    SEval (UnifiedMetaphysicsPhase2.unary (deep X z) (@esse X A z))
      (UnifiedMetaphysicsPhase2.binary (deep X z) (witness z X)) ρ f ↔
    SEval (UnifiedMetaphysicsPhase2.unary (deep X z) (@esse X A z))
      (UnifiedMetaphysicsPhase2.binary (deep X z) (witness z X)) σ f := by
  cases x with
  | inr i => exact hx.elim
  | inl a =>
    cases y with
    | inr i => exact hy.elim
    | inl b =>
      let s : Domain X A z → Domain X A z := move z a b
      have hs : Symmetry (deep X z) (@esse X A z) (witness z X) s :=
        sym_invol (m := deep X z) (E := @esse X A z) (H := witness z X)
          s (move_invol z a b) (move_esse z a b)
          (simple_joint (@esse X A z) s (move_injective z a b) (move_esse z a b))
      have hu : ∀ u w, UnifiedMetaphysicsPhase2.unary (deep X z) (@esse X A z) u w ↔
          UnifiedMetaphysicsPhase2.unary (deep X z) (@esse X A z) u (s w) := by
        intro u w
        exact PropertyCompletenessAudit.pullback_invariant _ u w (s w) (UnifiedMetaphysicsPhase2.sym_profile hs w)
      have hb : ∀ k u v, UnifiedMetaphysicsPhase2.binary (deep X z) (witness z X) k u v ↔
          UnifiedMetaphysicsPhase2.binary (deep X z) (witness z X) k (s u) (s v) := by
        intro k u v
        cases k with
        | none => exact move_deep z a b u v
        | some g => exact hs.joint g u v
      have h0 : σ 0 = s (ρ 0) := by
        rw [ht,hr]
        exact (congrArg Sum.inl (UnifiedMetaphysicsPhase3.exchange_left a b)).symm
      exact StructuralIndiscernibilityAudit.unary_orbit_indiscernible _ _ s hs.injective hs.surjective hu hb f hf ρ σ h0

def rootMap (X : Type) (x : X) : {w : Domain X A z // esse w} := ⟨Sum.inl x,True.intro⟩

theorem rootMap_injective (X : Type) : Function.Injective (rootMap z X) := by
  intro x y h; exact Sum.inl.inj (congrArg Subtype.val h)

theorem rootMap_surjective (X : Type) : Function.Surjective (rootMap z X) := by
  rintro ⟨z,hz⟩
  cases z with
  | inl x => exact ⟨x,Subtype.ext rfl⟩
  | inr i => exact hz.elim

noncomputable def rootEquiv (X : Type) : X ≃ {w : Domain X A z // esse w} :=
  Equiv.ofBijective (rootMap z X) ⟨rootMap_injective z X,rootMap_surjective z X⟩

theorem single_unique : ExactlyOne (deep Unit z) (@esse Unit A z) := by
  refine ⟨Sum.inl (),True.intro,?_⟩
  intro y hy
  cases y with
  | inl u => cases u; rfl
  | inr i => exact hy.elim

theorem twin_not_unique : ¬ ExactlyOne (deep Bool z) (@esse Bool A z) := by
  rintro ⟨x,hx,hall⟩
  have h : (Sum.inl false : Domain Bool A z) = Sum.inl true := (hall (Sum.inl false) True.intro).trans (hall (Sum.inl true) True.intro).symm
  have he : false = true := Sum.inl.inj h
  cases he

theorem family_expanded (X : Type) (a : X) (hz : ∀ i : A, z ≤ i) (p : A) (hp : z < p) (hw : WellFounded ((· < ·) : A → A → Prop)) :
    ExpandedBase (deep X z) (@esse X A z) (witness z X) := by
  exact ⟨flat_base z X a p hp,deep_esse z X a hz p hp,deep_participation_sound z X hz,
    deep_participation_universal z X,deep_participation_total z X a,deep_actualization z X a hz p hp,
    deep_wellFounded z X hw,deep_no_regress z X hw,deep_indiscernible z X⟩

-- Exact realization of the supplied rank order, rather than a mere bound.
noncomputable def point (X : Type) (a : X) (i : A) : Domain X A z := by
  classical
  exact if h : i = z then Sum.inl a else Sum.inr ⟨i,h⟩

theorem point_rank (X : Type) (a : X) (i : A) : rank z (point z X a i) = i := by
  classical
  by_cases h : i = z
  · subst i; simp [point,rank]
  · simp [point,h,rank]

theorem rank_surjective (X : Type) (a : X) : Function.Surjective (rank z : Domain X A z → A) :=
  fun i => ⟨point z X a i,point_rank z X a i⟩

theorem point_order (X : Type) (a : X) (i j : A) :
    (deep X z).R (point z X a i) (point z X a j) ↔ i < j := by
  change (rank z (point z X a i) < rank z (point z X a j)) ↔ i < j
  rw [point_rank,point_rank]

-- In a partial order, matching predecessor sets need not determine a rank.
theorem rank_equal_implies_same_predecessors (X : Type) (x y : Domain X A z)
    (h : rank z x = rank z y) :
    ∀ w : Domain X A z, (deep X z).R w x ↔ (deep X z).R w y := by
  intro w
  change (rank z w < rank z x) ↔ rank z w < rank z y
  rw [h]

theorem same_predecessors_excludes_comparison (X : Type) (x y : Domain X A z)
    (h : ∀ w : Domain X A z, (deep X z).R w x ↔ (deep X z).R w y) :
    ¬ (deep X z).R x y ∧ ¬ (deep X z).R y x := by
  constructor
  · intro hxy
    exact (lt_irrefl (rank z x)) ((h x).2 hxy)
  · intro hyx
    exact (lt_irrefl (rank z y)) ((h y).1 hyx)

theorem rank_nonzero_injective (X : Type) (x y : Domain X A z)
    (hx : ¬ esse x) (hy : ¬ esse y) (h : rank z x = rank z y) : x = y := by
  cases x with
  | inl a => exact (hx True.intro).elim
  | inr i =>
    cases y with
    | inl b => exact (hy True.intro).elim
    | inr j => exact congrArg Sum.inr (Subtype.ext h)

-- This predicate gives the rank quotient exactly the partial order A:
-- rank is onto; the relation is precisely strict comparison of ranks.
def ExactRankOrder (m : Model) (E : m.D → Prop) (A : Type) [PartialOrder A] (z : A) : Prop :=
  ∃ r : m.D → A, Function.Surjective r ∧
    (∀ x, E x ↔ r x = z) ∧
    (∀ x y, m.R x y ↔ r x < r y) ∧
    (∀ x y, ¬ E x → ¬ E y → r x = r y → x = y)

theorem exact_rank_order (X : Type) (a : X) : ExactRankOrder (deep X z) (@esse X A z) A z :=
  ⟨rank z,rank_surjective z X a,fun x => (rank_zero_iff z x).symm,
    fun _ _ => Iff.rfl,rank_nonzero_injective z X⟩

-- Every nontrivial small well-founded partial order with a least rank is admitted,
-- simultaneously with every nonempty small type of primitive sources.
theorem expanded_arbitrary_cardinality_partial_order (X : Type) (hX : Nonempty X)
    (hz : ∀ i : A, z ≤ i) (p : A) (hp : z < p) (hw : WellFounded ((· < ·) : A → A → Prop)) :
    ∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ ExactRankOrder m E A z ∧ Nonempty (X ≃ {x : m.D // E x}) := by
  obtain ⟨a⟩ := hX
  exact ⟨deep X z,@esse X A z,witness z X,family_expanded z X a hz p hp hw,
    exact_rank_order z X a,⟨rootEquiv z X⟩⟩

theorem expanded_uniqueness_independent_at_each_order
    (hz : ∀ i : A, z ≤ i) (p : A) (hp : z < p) (hw : WellFounded ((· < ·) : A → A → Prop)) :
    (∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ ExactRankOrder m E A z ∧ ExactlyOne m E) ∧
    (∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ ExactRankOrder m E A z ∧ ¬ ExactlyOne m E) :=
  ⟨⟨deep Unit z,@esse Unit A z,witness z Unit,family_expanded z Unit () hz p hp hw,
      exact_rank_order z Unit (),single_unique z⟩,
   ⟨deep Bool z,@esse Bool A z,witness z Bool,family_expanded z Bool false hz p hp hw,
      exact_rank_order z Bool false,twin_not_unique z⟩⟩


-- A branching and reconverging dependency diagram, not necessarily a cover diagram.
def ForkJoin (m : Model) : Prop :=
  ∃ a b c d : m.D, m.R a b ∧ m.R a c ∧ m.R b d ∧ m.R c d ∧
    b ≠ c ∧ ¬ m.R b c ∧ ¬ m.R c b

theorem rank_fork_join (X : Type) (a : X) (i j k l : A)
    (hij : i < j) (hik : i < k) (hjl : j < l) (hkl : k < l)
    (hjk : j ≠ k) (hnjk : ¬ j < k) (hnkj : ¬ k < j) : ForkJoin (deep X z) := by
  refine ⟨point z X a i,point z X a j,point z X a k,point z X a l,
    (point_order z X a i j).2 hij,(point_order z X a i k).2 hik,
    (point_order z X a j l).2 hjl,(point_order z X a k l).2 hkl,?_,?_,?_⟩
  · intro h
    apply hjk
    have he := congrArg (rank z : Domain X A z → A) h
    simpa only [point_rank] using he
  · intro h; exact hnjk ((point_order z X a j k).1 h)
  · intro h; exact hnkj ((point_order z X a k j).1 h)

theorem expanded_fork_join_arbitrary_cardinality (X : Type) (hX : Nonempty X)
    (hz : ∀ i : A, z ≤ i) (hw : WellFounded ((· < ·) : A → A → Prop))
    (j k l : A) (hj : z < j) (hk : z < k) (hjl : j < l) (hkl : k < l)
    (hne : j ≠ k) (hnjk : ¬ j < k) (hnkj : ¬ k < j) :
    ∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ ExactRankOrder m E A z ∧ ForkJoin m ∧
      Nonempty (X ≃ {x : m.D // E x}) := by
  obtain ⟨a⟩ := hX
  exact ⟨deep X z,@esse X A z,witness z X,family_expanded z X a hz j hj hw,
    exact_rank_order z X a,rank_fork_join z X a z j k l hj hk hjl hkl hne hnjk hnkj,
    ⟨rootEquiv z X⟩⟩

theorem expanded_fork_join_uniqueness_independent
    (hz : ∀ i : A, z ≤ i) (hw : WellFounded ((· < ·) : A → A → Prop))
    (j k l : A) (hj : z < j) (hk : z < k) (hjl : j < l) (hkl : k < l)
    (hne : j ≠ k) (hnjk : ¬ j < k) (hnkj : ¬ k < j) :
    (∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ ExactRankOrder m E A z ∧ ForkJoin m ∧ ExactlyOne m E) ∧
    (∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ ExactRankOrder m E A z ∧ ForkJoin m ∧ ¬ ExactlyOne m E) :=
  ⟨⟨deep Unit z,@esse Unit A z,witness z Unit,family_expanded z Unit () hz j hj hw,
    exact_rank_order z Unit (),rank_fork_join z Unit () z j k l hj hk hjl hkl hne hnjk hnkj,
    single_unique z⟩,
   ⟨deep Bool z,@esse Bool A z,witness z Bool,family_expanded z Bool false hz j hj hw,
    exact_rank_order z Bool false,rank_fork_join z Bool false z j k l hj hk hjl hkl hne hnjk hnkj,
    twin_not_unique z⟩⟩

-- A concrete non-linear rank order: the componentwise order on Bool × Bool.
abbrev Diamond := Bool × Bool

def bottom : Diamond := (false,false)
def left : Diamond := (true,false)
def right : Diamond := (false,true)
def top : Diamond := (true,true)

def diamondMeasure (x : Diamond) : Nat := (if x.1 then 1 else 0) + (if x.2 then 1 else 0)

theorem diamond_bottom (x : Diamond) : bottom ≤ x := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> decide

-- Expose the product order explicitly before finite decision procedures.
private theorem diamond_lt_iff (x y : Diamond) :
    x < y ↔ (x.1 ≤ y.1 ∧ x.2 ≤ y.2) ∧ ¬ (y.1 ≤ x.1 ∧ y.2 ≤ x.2) := by
  exact lt_iff_le_not_ge

theorem diamond_measure_lt (x y : Diamond) : x < y → diamondMeasure x < diamondMeasure y := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [diamond_lt_iff] <;> decide

theorem diamond_wellFounded : WellFounded ((· < ·) : Diamond → Diamond → Prop) := by
  refine ⟨fun x => ?_⟩
  refine (measure diamondMeasure).wf.induction
    (C := fun u : Diamond => Acc ((· < ·) : Diamond → Diamond → Prop) u) x ?_
  intro u ih
  refine Acc.intro u ?_
  intro v hv
  apply ih v
  change diamondMeasure v < diamondMeasure u
  exact diamond_measure_lt v u hv

theorem diamond_edges : bottom < left ∧ bottom < right ∧ left < top ∧ right < top ∧
    left ≠ right ∧ ¬ left < right ∧ ¬ right < left := by
  simp only [diamond_lt_iff]
  decide

theorem diamond_same_predecessors (w : Diamond) : w < left ↔ w < right := by
  rcases w with ⟨a,b⟩
  cases a <;> cases b <;> simp only [diamond_lt_iff] <;> decide

theorem diamond_distinct_same_predecessors (X : Type) (a : X) :
    ∃ x y : (deep X bottom).D, ¬ esse x ∧ ¬ esse y ∧ x ≠ y ∧
      rank bottom x ≠ rank bottom y ∧
      (∀ w : (deep X bottom).D, (deep X bottom).R w x ↔ (deep X bottom).R w y) := by
  refine ⟨point bottom X a left,point bottom X a right,?_,?_,?_,?_,?_⟩
  · intro h
    have he := (rank_zero_iff bottom (point bottom X a left)).2 h
    rw [point_rank] at he
    exact (ne_of_gt diamond_edges.1) he
  · intro h
    have he := (rank_zero_iff bottom (point bottom X a right)).2 h
    rw [point_rank] at he
    exact (ne_of_gt diamond_edges.2.1) he
  · intro h
    have he := congrArg (rank bottom : Domain X Diamond bottom → Diamond) h
    exact diamond_edges.2.2.2.2.1 (by simpa only [point_rank] using he)
  · rw [point_rank,point_rank]
    exact diamond_edges.2.2.2.2.1
  · intro w
    change (rank bottom w < rank bottom (point bottom X a left)) ↔
      rank bottom w < rank bottom (point bottom X a right)
    rw [point_rank,point_rank]
    exact diamond_same_predecessors (rank bottom w)

theorem diamond_arbitrary_cardinality (X : Type) (hX : Nonempty X) :
    ∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ ExactRankOrder m E Diamond bottom ∧ ForkJoin m ∧
      Nonempty (X ≃ {x : m.D // E x}) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := diamond_edges
  exact expanded_fork_join_arbitrary_cardinality bottom X hX diamond_bottom diamond_wellFounded
    left right top h1 h2 h3 h4 h5 h6 h7

theorem diamond_uniqueness_independent :
    (∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ ExactRankOrder m E Diamond bottom ∧ ForkJoin m ∧ ExactlyOne m E) ∧
    (∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ ExactRankOrder m E Diamond bottom ∧ ForkJoin m ∧ ¬ ExactlyOne m E) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := diamond_edges
  exact expanded_fork_join_uniqueness_independent bottom diamond_bottom diamond_wellFounded
    left right top h1 h2 h3 h4 h5 h6 h7

end OIT.UnifiedMetaphysicsPhase9

#print axioms OIT.UnifiedMetaphysicsPhase9.rank_zero_iff
#print axioms OIT.UnifiedMetaphysicsPhase9.rank_positive
#print axioms OIT.UnifiedMetaphysicsPhase9.flat_sub_deep
#print axioms OIT.UnifiedMetaphysicsPhase9.deep_basis
#print axioms OIT.UnifiedMetaphysicsPhase9.deep_root
#print axioms OIT.UnifiedMetaphysicsPhase9.deep_coverage
#print axioms OIT.UnifiedMetaphysicsPhase9.deep_esse
#print axioms OIT.UnifiedMetaphysicsPhase9.flat_basis
#print axioms OIT.UnifiedMetaphysicsPhase9.flat_root
#print axioms OIT.UnifiedMetaphysicsPhase9.flat_coverage
#print axioms OIT.UnifiedMetaphysicsPhase9.flat_old
#print axioms OIT.UnifiedMetaphysicsPhase9.flat_common
#print axioms OIT.UnifiedMetaphysicsPhase9.move_invol
#print axioms OIT.UnifiedMetaphysicsPhase9.move_injective
#print axioms OIT.UnifiedMetaphysicsPhase9.move_esse
#print axioms OIT.UnifiedMetaphysicsPhase9.move_rank
#print axioms OIT.UnifiedMetaphysicsPhase9.move_deep
#print axioms OIT.UnifiedMetaphysicsPhase9.move_sym
#print axioms OIT.UnifiedMetaphysicsPhase9.flat_orbit
#print axioms OIT.UnifiedMetaphysicsPhase9.flat_base
#print axioms OIT.UnifiedMetaphysicsPhase9.deep_participation_sound
#print axioms OIT.UnifiedMetaphysicsPhase9.deep_participation_universal
#print axioms OIT.UnifiedMetaphysicsPhase9.deep_participation_total
#print axioms OIT.UnifiedMetaphysicsPhase9.deep_actualization
#print axioms OIT.UnifiedMetaphysicsPhase9.deep_wellFounded
#print axioms OIT.UnifiedMetaphysicsPhase9.deep_no_regress
#print axioms OIT.UnifiedMetaphysicsPhase9.deep_indiscernible
#print axioms OIT.UnifiedMetaphysicsPhase9.rootMap_injective
#print axioms OIT.UnifiedMetaphysicsPhase9.rootMap_surjective
#print axioms OIT.UnifiedMetaphysicsPhase9.single_unique
#print axioms OIT.UnifiedMetaphysicsPhase9.twin_not_unique
#print axioms OIT.UnifiedMetaphysicsPhase9.family_expanded
#print axioms OIT.UnifiedMetaphysicsPhase9.point_rank
#print axioms OIT.UnifiedMetaphysicsPhase9.rank_surjective
#print axioms OIT.UnifiedMetaphysicsPhase9.point_order
#print axioms OIT.UnifiedMetaphysicsPhase9.rank_equal_implies_same_predecessors
#print axioms OIT.UnifiedMetaphysicsPhase9.same_predecessors_excludes_comparison
#print axioms OIT.UnifiedMetaphysicsPhase9.rank_nonzero_injective
#print axioms OIT.UnifiedMetaphysicsPhase9.exact_rank_order
#print axioms OIT.UnifiedMetaphysicsPhase9.expanded_arbitrary_cardinality_partial_order
#print axioms OIT.UnifiedMetaphysicsPhase9.expanded_uniqueness_independent_at_each_order
#print axioms OIT.UnifiedMetaphysicsPhase9.rank_fork_join
#print axioms OIT.UnifiedMetaphysicsPhase9.expanded_fork_join_arbitrary_cardinality
#print axioms OIT.UnifiedMetaphysicsPhase9.expanded_fork_join_uniqueness_independent
#print axioms OIT.UnifiedMetaphysicsPhase9.diamond_bottom
#print axioms OIT.UnifiedMetaphysicsPhase9.diamond_measure_lt
#print axioms OIT.UnifiedMetaphysicsPhase9.diamond_wellFounded
#print axioms OIT.UnifiedMetaphysicsPhase9.diamond_edges
#print axioms OIT.UnifiedMetaphysicsPhase9.diamond_same_predecessors
#print axioms OIT.UnifiedMetaphysicsPhase9.diamond_distinct_same_predecessors
#print axioms OIT.UnifiedMetaphysicsPhase9.diamond_arbitrary_cardinality
#print axioms OIT.UnifiedMetaphysicsPhase9.diamond_uniqueness_independent
#print axioms OIT.UnifiedMetaphysicsPhase9.rootEquiv
#eval Lean.versionString

namespace OIT.UnifiedMetaphysicsPhase10
open OIT
open OIT.SimplicityTest (Root)
open OIT.ThomisticAudit (EsseBase ExactlyOne)
open OIT.UnifiedMetaphysicsAudit (Common common_of_old)
open OIT.UnifiedMetaphysicsPhase2 (Base Orbit Symmetry simpleWitness simple_sound simple_total simple_symmetric simple_joint sym_invol build)
open OIT.UnifiedMetaphysicsPhase5 (ExpandedBase)
open OIT.StructuralIndiscernibilityAudit (SFormula Scoped SEval)

/- Direct relational construction. X is the primitive domain, Y the derived
   domain, S the exact internal dependency relation on Y. No rank map or
   order instance is used. Transitivity is required by Skeleton itself. -/
abbrev Domain (X Y : Type) := X ⊕ Y

def esse {X Y : Type} : Domain X Y → Prop
  | Sum.inl _ => True
  | Sum.inr _ => False

def edge {X Y : Type} (S : Y → Y → Prop) : Domain X Y → Domain X Y → Prop
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr u, Sum.inr v => S u v
  | _, _ => False

abbrev deep (X : Type) {Y : Type} (S : Y → Y → Prop) : Model where
  D := Domain X Y
  R := edge S
  sphere := fun _ => True
  marker := fun x => ¬ esse x

abbrev flat (X Y : Type) : Model where
  D := Domain X Y
  R := fun x y => esse x ∧ ¬ esse y
  sphere := fun _ => True
  marker := fun x => ¬ esse x

variable {X Y : Type} (S : Y → Y → Prop)

theorem edge_irrefl (hi : ∀ y, ¬ S y y) (x : Domain X Y) : ¬ edge S x x := by
  cases x with
  | inl a => exact fun h => h
  | inr y => exact hi y

theorem edge_trans (ht : ∀ u v w, S u v → S v w → S u w)
    (x y z : Domain X Y) (hxy : edge S x y) (hyz : edge S y z) : edge S x z := by
  cases z with
  | inl c => cases y <;> exact hyz.elim
  | inr w =>
    cases y with
    | inl b => cases x <;> exact hxy.elim
    | inr v =>
      cases x with
      | inl a => exact True.intro
      | inr u => exact ht u v w hxy hyz

theorem no_incoming (x y : Domain X Y) (hy : esse y) : ¬ edge S x y := by
  cases y with
  | inl b => cases x <;> exact fun h => h
  | inr v => exact hy.elim

theorem flat_sub_deep (x y : Domain X Y) (h : (flat X Y).R x y) : edge S x y := by
  cases x with
  | inr u => exact h.1.elim
  | inl a =>
    cases y with
    | inl b => exact (h.2 True.intro).elim
    | inr v => exact True.intro

theorem deep_basis (a : X) (b : Y) (hi : ∀ y, ¬ S y y)
    (ht : ∀ u v w, S u v → S v w → S u w) : Basis (deep X S) := by
  refine ⟨⟨edge_irrefl S hi,edge_trans S ht,?_,?_⟩,?_,?_⟩
  · intro x y h; exact ⟨True.intro,True.intro⟩
  · exact ⟨Sum.inl a,True.intro⟩
  · exact ⟨Sum.inr b,fun h => h⟩
  · intro y hy; exact ⟨Sum.inl a,flat_sub_deep S (Sum.inl a) y ⟨True.intro,hy⟩⟩

theorem deep_root (a : X) (x : Domain X Y) : Root (deep X S) x ↔ esse x := by
  constructor
  · intro h
    cases x with
    | inl c => exact True.intro
    | inr y => exact (h.2 ⟨Sum.inl a,True.intro⟩).elim
  · intro h; exact ⟨True.intro,fun ⟨y,hy⟩ => no_incoming S y x h hy⟩

theorem deep_coverage (a : X) : BridgeOmega (deep X S) := by
  intro x hx
  cases x with
  | inl c => exact ⟨Sum.inl c,True.intro,((deep_root S a (Sum.inl c)).2 True.intro).2,Or.inl rfl⟩
  | inr y => exact ⟨Sum.inl a,True.intro,((deep_root S a (Sum.inl a)).2 True.intro).2,Or.inr True.intro⟩

theorem deep_esse (a : X) (b : Y) (hi : ∀ y, ¬ S y y)
    (ht : ∀ u v w, S u v → S v w → S u w) :
    EsseBase (deep X S) (@esse X Y) (fun x => ¬ esse x) (fun _ _ => False)
      (fun _ _ => False) (fun _ _ => False) (deep X S).R := by
  refine ⟨deep_basis S a b hi ht,deep_coverage S a,?_,⟨Sum.inl a,True.intro⟩,?_,?_,?_⟩
  · exact ⟨fun x h => h,fun x y w h _ => h.elim⟩
  · intro x; exact (deep_root S a x).symm
  · intro x hx; exact ⟨fun ⟨y,hy⟩ => hy,fun h => h hx⟩
  · intro x y hx hy; exact ⟨fun h => h,fun h => h,no_incoming S x y hy⟩

theorem flat_basis (a : X) (b : Y) : Basis (flat X Y) := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · intro x h; exact h.2 h.1
  · intro x y z hxy hyz; exact (hxy.2 hyz.1).elim
  · intro x y h; exact ⟨True.intro,True.intro⟩
  · exact ⟨Sum.inl a,True.intro⟩
  · exact ⟨Sum.inr b,fun h => h⟩
  · intro y hy; exact ⟨Sum.inl a,True.intro,hy⟩

theorem flat_root (a : X) (x : Domain X Y) : Root (flat X Y) x ↔ esse x := by
  constructor
  · intro h
    cases x with
    | inl c => exact True.intro
    | inr y => exact (h.2 ⟨Sum.inl a,True.intro,fun h => h⟩).elim
  · intro h; exact ⟨True.intro,fun ⟨y,hy⟩ => hy.2 h⟩

theorem flat_coverage (a : X) : BridgeOmega (flat X Y) := by
  intro x hx
  cases x with
  | inl c => exact ⟨Sum.inl c,True.intro,((flat_root (Y := Y) c (Sum.inl c)).2 True.intro).2,Or.inl rfl⟩
  | inr y => exact ⟨Sum.inl a,True.intro,((flat_root (Y := Y) a (Sum.inl a)).2 True.intro).2,Or.inr ⟨True.intro,fun h => h⟩⟩

theorem flat_old (a : X) (b : Y) :
    EsseBase (flat X Y) (@esse X Y) (fun _ => False) (fun _ _ => False)
      (fun _ _ => False) (fun _ _ => False) (fun _ _ => False) := by
  refine ⟨flat_basis a b,flat_coverage (Y := Y) a,?_,⟨Sum.inl a,True.intro⟩,?_,?_,?_⟩
  · exact ⟨fun x h => h,fun x y z h _ => h.elim⟩
  · intro x; exact (flat_root a x).symm
  · intro x hx; exact ⟨fun ⟨y,hy⟩ => hy,fun h => h⟩
  · intro x y hx hy; exact ⟨fun h => h,fun h => h,fun h => h⟩

theorem flat_common (a : X) (b : Y) : Common (flat X Y) (@esse X Y) :=
  common_of_old (flat X Y) (@esse X Y) (flat_old a b) (fun _ => True.intro)
    (fun _ _ => Iff.rfl) ⟨Sum.inr b,fun h => h⟩

noncomputable def move (a b : X) : Domain X Y → Domain X Y
  | Sum.inl x => Sum.inl (UnifiedMetaphysicsPhase3.exchange a b x)
  | Sum.inr y => Sum.inr y

theorem move_invol (a b : X) (x : Domain X Y) : move a b (move a b x) = x := by
  cases x with
  | inl c => exact congrArg Sum.inl (UnifiedMetaphysicsPhase3.exchange_involutive a b c)
  | inr y => rfl

theorem move_injective (a b : X) : Function.Injective (move a b : Domain X Y → Domain X Y) := by
  intro x y h
  exact (move_invol a b x).symm.trans ((congrArg (move a b) h).trans (move_invol a b y))

theorem move_esse (a b : X) (x : Domain X Y) : esse x ↔ esse (move a b x) := by
  cases x <;> exact Iff.rfl

theorem move_deep (a b : X) (x y : Domain X Y) : edge S x y ↔ edge S (move a b x) (move a b y) := by
  cases x <;> cases y <;> exact Iff.rfl

def witness (X Y : Type) : Bool → Domain X Y → Domain X Y → Prop := simpleWitness (@esse X Y)

theorem move_sym (a b : X) : Symmetry (flat X Y) (@esse X Y) (witness X Y) (move a b) :=
  sym_invol (m := flat X Y) (E := @esse X Y) (H := witness X Y) (move a b)
    (move_invol a b) (move_esse a b) (simple_joint (@esse X Y) (move a b) (move_injective a b) (move_esse a b))

theorem flat_orbit (X Y : Type) : Orbit (flat X Y) (@esse X Y) (witness X Y) := by
  intro x y hx hy
  cases x with
  | inr u => exact hx.elim
  | inl a =>
    cases y with
    | inr v => exact hy.elim
    | inl b => exact ⟨move a b,move_sym (Y := Y) a b,congrArg Sum.inl (UnifiedMetaphysicsPhase3.exchange_left a b)⟩

theorem flat_base (a : X) (b : Y) : Base (flat X Y) (@esse X Y) (witness X Y) :=
  build (flat X Y) (@esse X Y) (witness X Y) (flat_common a b)
    (simple_sound _) (simple_total _) (simple_symmetric _) (flat_orbit X Y)

theorem deep_participation_sound : ParticipationAudit.Sound (deep X S) (@esse X Y) (flat X Y).R := by
  intro x y h; exact ⟨h.1,⟨True.intro,h.2⟩,flat_sub_deep S x y h⟩

theorem deep_participation_universal : ParticipationAudit.Universal (deep X S) (@esse X Y) (flat X Y).R := by
  intro x y hx hy; exact ⟨hx,hy.2⟩

theorem deep_participation_total (a : X) : ParticipationAudit.Total (deep X S) (@esse X Y) (flat X Y).R := by
  intro y hy; exact ⟨Sum.inl a,True.intro,hy.2⟩

theorem deep_actualization (a : X) (b : Y) :
    ThomisticAudit.ActualizationBase (deep X S) (fun x => ¬ esse x) (deep X S).R := by
  refine ⟨fun _ _ h => h,?_,⟨Sum.inl a,Sum.inr b,True.intro⟩⟩
  intro x y h hy; exact no_incoming S x y hy h

theorem deep_wellFounded (hw : WellFounded S) : WellFounded (deep X S).R := by
  have hroot : ∀ a : X, Acc (deep X S).R (Sum.inl a) := by
    intro a; refine Acc.intro _ ?_
    intro x h; exact (no_incoming S x (Sum.inl a) True.intro h).elim
  have hderived : ∀ y : Y, Acc (deep X S).R (Sum.inr y) := by
    intro y
    refine hw.induction (C := fun v => Acc (deep X S).R (Sum.inr v)) y ?_
    intro v ih
    refine Acc.intro _ ?_
    intro x hx
    cases x with
    | inl a => exact hroot a
    | inr u => exact ih u hx
  refine ⟨?_⟩
  intro x
  cases x with
  | inl a => exact hroot a
  | inr y => exact hderived y

theorem deep_no_regress (hw : WellFounded S) : ¬ Extension.HasRegress (deep X S) := by
  rintro ⟨f,hf⟩
  have aux : ∀ w : Domain X Y, ∀ g : Nat → Domain X Y, g 0 = w →
      (∀ n, (deep X S).R (g (n+1)) (g n)) → False := by
    intro w
    refine (deep_wellFounded (X := X) S hw).induction (C := fun x => ∀ g : Nat → Domain X Y, g 0 = x →
      (∀ n, (deep X S).R (g (n+1)) (g n)) → False) w ?_
    intro x ih g h0 hg
    have hs : (deep X S).R (g 1) x := by
      rw [← h0]; exact hg 0
    exact ih (g 1) hs (fun n => g (n+1)) rfl (fun n => hg (n+1))
  exact aux (f 0) f rfl hf

theorem deep_indiscernible (x y : Domain X Y) (hx : esse x) (hy : esse y)
    (f : SFormula (Bool → Prop) (Option Bool)) (hf : Scoped 1 f)
    (ρ σ : Nat → Domain X Y) (hr : ρ 0 = x) (ht : σ 0 = y) :
    SEval (UnifiedMetaphysicsPhase2.unary (deep X S) (@esse X Y))
      (UnifiedMetaphysicsPhase2.binary (deep X S) (witness X Y)) ρ f ↔
    SEval (UnifiedMetaphysicsPhase2.unary (deep X S) (@esse X Y))
      (UnifiedMetaphysicsPhase2.binary (deep X S) (witness X Y)) σ f := by
  cases x with
  | inr u => exact hx.elim
  | inl a =>
    cases y with
    | inr v => exact hy.elim
    | inl b =>
      let s : Domain X Y → Domain X Y := move a b
      have hs : Symmetry (deep X S) (@esse X Y) (witness X Y) s :=
        sym_invol (m := deep X S) (E := @esse X Y) (H := witness X Y)
          s (move_invol a b) (move_esse a b)
          (simple_joint (@esse X Y) s (move_injective a b) (move_esse a b))
      have hu : ∀ u w, UnifiedMetaphysicsPhase2.unary (deep X S) (@esse X Y) u w ↔
          UnifiedMetaphysicsPhase2.unary (deep X S) (@esse X Y) u (s w) := by
        intro u w
        exact PropertyCompletenessAudit.pullback_invariant _ u w (s w) (UnifiedMetaphysicsPhase2.sym_profile hs w)
      have hb : ∀ k u v, UnifiedMetaphysicsPhase2.binary (deep X S) (witness X Y) k u v ↔
          UnifiedMetaphysicsPhase2.binary (deep X S) (witness X Y) k (s u) (s v) := by
        intro k u v
        cases k with
        | none => exact move_deep S a b u v
        | some g => exact hs.joint g u v
      have h0 : σ 0 = s (ρ 0) := by
        rw [ht,hr]
        exact (congrArg Sum.inl (UnifiedMetaphysicsPhase3.exchange_left a b)).symm
      exact StructuralIndiscernibilityAudit.unary_orbit_indiscernible _ _ s hs.injective hs.surjective hu hb f hf ρ σ h0

def rootMap (X Y : Type) (x : X) : {w : Domain X Y // esse w} := ⟨Sum.inl x,True.intro⟩

theorem rootMap_injective (X Y : Type) : Function.Injective (rootMap X Y) := by
  intro x y h; exact Sum.inl.inj (congrArg Subtype.val h)

theorem rootMap_surjective (X Y : Type) : Function.Surjective (rootMap X Y) := by
  rintro ⟨z,hz⟩
  cases z with
  | inl x => exact ⟨x,Subtype.ext rfl⟩
  | inr y => exact hz.elim

noncomputable def rootEquiv (X Y : Type) : X ≃ {w : Domain X Y // esse w} :=
  Equiv.ofBijective (rootMap X Y) ⟨rootMap_injective X Y,rootMap_surjective X Y⟩

theorem single_unique : ExactlyOne (deep Unit S) (@esse Unit Y) := by
  refine ⟨Sum.inl (),True.intro,?_⟩
  intro y hy
  cases y with
  | inl u => cases u; rfl
  | inr v => exact hy.elim

theorem twin_not_unique : ¬ ExactlyOne (deep Bool S) (@esse Bool Y) := by
  rintro ⟨x,hx,hall⟩
  have h : (Sum.inl false : Domain Bool Y) = Sum.inl true := (hall (Sum.inl false) True.intro).trans (hall (Sum.inl true) True.intro).symm
  have he : false = true := Sum.inl.inj h
  cases he

theorem family_expanded (a : X) (b : Y) (hi : ∀ y, ¬ S y y)
    (ht : ∀ u v w, S u v → S v w → S u w) (hw : WellFounded S) :
    ExpandedBase (deep X S) (@esse X Y) (witness X Y) := by
  exact ⟨flat_base a b,deep_esse S a b hi ht,deep_participation_sound (X := X) S,
    deep_participation_universal (X := X) S,deep_participation_total S a,deep_actualization S a b,
    deep_wellFounded (X := X) S hw,deep_no_regress (X := X) S hw,deep_indiscernible S⟩

-- Exact induced derived substructure: no edges are added or deleted on Y.
def ExactDerived (m : Model) (E : m.D → Prop) {Y : Type} (S : Y → Y → Prop) : Prop :=
  ∃ i : Y → m.D, Function.Injective i ∧ (∀ x, ¬ E x ↔ ∃ y, i y = x) ∧
    ∀ u v, m.R (i u) (i v) ↔ S u v

theorem exact_derived (X : Type) : ExactDerived (deep X S) (@esse X Y) S := by
  refine ⟨Sum.inr,?_,?_,fun _ _ => Iff.rfl⟩
  · intro u v h; exact Sum.inr.inj h
  · intro x
    cases x with
    | inl a =>
      constructor
      · intro h; exact (h True.intro).elim
      · rintro ⟨y,hy⟩; cases hy
    | inr b =>
      exact ⟨fun _ => ⟨b,rfl⟩,fun _ h => h⟩

theorem arbitrary_cardinality_exact_derived (X : Type) (hX : Nonempty X) (hY : Nonempty Y)
    (hi : ∀ y, ¬ S y y) (ht : ∀ u v w, S u v → S v w → S u w) (hw : WellFounded S) :
    ∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ ExactDerived m E S ∧ Nonempty (X ≃ {x : m.D // E x}) := by
  obtain ⟨a⟩ := hX
  obtain ⟨b⟩ := hY
  exact ⟨deep X S,@esse X Y,witness X Y,family_expanded S a b hi ht hw,
    exact_derived S X,⟨rootEquiv X Y⟩⟩

theorem uniqueness_independent_fixed_derived (hY : Nonempty Y)
    (hi : ∀ y, ¬ S y y) (ht : ∀ u v w, S u v → S v w → S u w) (hw : WellFounded S) :
    (∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ ExactDerived m E S ∧ ExactlyOne m E) ∧
    (∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ ExactDerived m E S ∧ ¬ ExactlyOne m E) := by
  obtain ⟨b⟩ := hY
  exact ⟨⟨deep Unit S,@esse Unit Y,witness Unit Y,family_expanded S () b hi ht hw,
      exact_derived S Unit,single_unique S⟩,
    ⟨deep Bool S,@esse Bool Y,witness Bool Y,family_expanded S false b hi ht hw,
      exact_derived S Bool,twin_not_unique S⟩⟩

-- Necessary cross-sector edges, not an arbitrary choice of the construction.
theorem expanded_cross_edge (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop)
    (h : ExpandedBase m E H) (x y : m.D) (hx : E x) (hy : ¬ E y) : m.R x y :=
  (h.sound x y ⟨hx,hy⟩).2.2

theorem expanded_no_incoming (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop)
    (h : ExpandedBase m E H) (x y : m.D) (hy : E y) : ¬ m.R x y := by
  intro hxy
  exact h.actualization.2.1 x y hxy hy

-- Reconstruct the R/E reduct of ANY expanded model from its two sectors.
abbrev Roots (m : Model) (E : m.D → Prop) := {x : m.D // E x}
abbrev DerivedSector (m : Model) (E : m.D → Prop) := {x : m.D // ¬ E x}
def sectorRel (m : Model) (E : m.D → Prop) (u v : DerivedSector m E) : Prop := m.R u.val v.val

def merge (m : Model) (E : m.D → Prop) : Domain (Roots m E) (DerivedSector m E) → m.D
  | Sum.inl x => x.val
  | Sum.inr y => y.val

theorem merge_injective (m : Model) (E : m.D → Prop) : Function.Injective (merge m E) := by
  intro x y h
  cases x with
  | inl a =>
    cases y with
    | inl b => exact congrArg Sum.inl (Subtype.ext h)
    | inr b =>
      change a.val = b.val at h
      exact (b.property (h ▸ a.property)).elim
  | inr a =>
    cases y with
    | inl b =>
      change a.val = b.val at h
      exact (a.property (h.symm ▸ b.property)).elim
    | inr b => exact congrArg Sum.inr (Subtype.ext h)

theorem merge_surjective (m : Model) (E : m.D → Prop) : Function.Surjective (merge m E) := by
  classical
  intro x
  by_cases h : E x
  · exact ⟨Sum.inl ⟨x,h⟩,rfl⟩
  · exact ⟨Sum.inr ⟨x,h⟩,rfl⟩

theorem merge_esse (m : Model) (E : m.D → Prop) (x : Domain (Roots m E) (DerivedSector m E)) :
    esse x ↔ E (merge m E x) := by
  cases x with
  | inl a => exact ⟨fun _ => a.property,fun _ => True.intro⟩
  | inr b => exact ⟨fun h => h.elim,b.property⟩

theorem merge_relation (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop)
    (h : ExpandedBase m E H) (x y : Domain (Roots m E) (DerivedSector m E)) :
    edge (sectorRel m E) x y ↔ m.R (merge m E x) (merge m E y) := by
  cases y with
  | inl b =>
    cases x with
    | inl a => exact ⟨fun hf => hf.elim,expanded_no_incoming m E H h a.val b.val b.property⟩
    | inr a => exact ⟨fun hf => hf.elim,expanded_no_incoming m E H h a.val b.val b.property⟩
  | inr b =>
    cases x with
    | inl a => exact ⟨fun _ => expanded_cross_edge m E H h a.val b.val a.property b.property,fun _ => True.intro⟩
    | inr a => exact Iff.rfl

theorem expanded_reduct_decomposition (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop)
    (h : ExpandedBase m E H) :
    ∃ i : Domain (Roots m E) (DerivedSector m E) → m.D, Function.Bijective i ∧
      (∀ x, esse x ↔ E (i x)) ∧ (∀ x y, edge (sectorRel m E) x y ↔ m.R (i x) (i y)) :=
  ⟨merge m E,⟨merge_injective m E,merge_surjective m E⟩,merge_esse m E,merge_relation m E H h⟩


-- Conversely an exactly realized derived relation must satisfy these conditions.
theorem realized_relation_necessary (m : Model) (E : m.D → Prop)
    (H : Bool → m.D → m.D → Prop) (h : ExpandedBase m E H)
    (he : ExactDerived m E S) :
    (∀ y, ¬ S y y) ∧ (∀ u v w, S u v → S v w → S u w) ∧ WellFounded S := by
  obtain ⟨i,hi,hr,hs⟩ := he
  have hsk : Skeleton m := h.esseBase.1.1
  refine ⟨?_,?_,?_⟩
  · intro y hy; exact hsk.1 (i y) ((hs y y).2 hy)
  · intro u v w huv hvw
    exact (hs u w).1 (hsk.2.1 (i u) (i v) (i w) ((hs u v).2 huv) ((hs v w).2 hvw))
  · have aux : ∀ x : m.D, ∀ y : Y, i y = x → Acc S y := by
      intro x
      refine h.wellFounded.induction (C := fun z => ∀ y : Y, i y = z → Acc S y) x ?_
      intro z ih y hy
      refine Acc.intro y ?_
      intro u hu
      have hh : m.R (i u) z := by
        rw [← hy]
        exact (hs u y).2 hu
      exact ih (i u) hh u rfl
    exact ⟨fun y => aux (i y) y rfl⟩

-- Full characterization for nonempty derived and primitive types.
theorem exact_realizability_iff (X : Type) (hX : Nonempty X) (hY : Nonempty Y) :
    (∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop),
      ExpandedBase m E H ∧ ExactDerived m E S ∧ Nonempty (X ≃ {x : m.D // E x})) ↔
    ((∀ y, ¬ S y y) ∧ (∀ u v w, S u v → S v w → S u w) ∧ WellFounded S) := by
  constructor
  · rintro ⟨m,E,H,h,he,hc⟩
    exact realized_relation_necessary S m E H h he
  · rintro ⟨hi,ht,hw⟩
    exact arbitrary_cardinality_exact_derived S X hX hY hi ht hw

end OIT.UnifiedMetaphysicsPhase10

#print axioms OIT.UnifiedMetaphysicsPhase10.edge_irrefl
#print axioms OIT.UnifiedMetaphysicsPhase10.edge_trans
#print axioms OIT.UnifiedMetaphysicsPhase10.no_incoming
#print axioms OIT.UnifiedMetaphysicsPhase10.flat_sub_deep
#print axioms OIT.UnifiedMetaphysicsPhase10.deep_basis
#print axioms OIT.UnifiedMetaphysicsPhase10.deep_root
#print axioms OIT.UnifiedMetaphysicsPhase10.deep_coverage
#print axioms OIT.UnifiedMetaphysicsPhase10.deep_esse
#print axioms OIT.UnifiedMetaphysicsPhase10.flat_basis
#print axioms OIT.UnifiedMetaphysicsPhase10.flat_root
#print axioms OIT.UnifiedMetaphysicsPhase10.flat_coverage
#print axioms OIT.UnifiedMetaphysicsPhase10.flat_old
#print axioms OIT.UnifiedMetaphysicsPhase10.flat_common
#print axioms OIT.UnifiedMetaphysicsPhase10.move_invol
#print axioms OIT.UnifiedMetaphysicsPhase10.move_injective
#print axioms OIT.UnifiedMetaphysicsPhase10.move_esse
#print axioms OIT.UnifiedMetaphysicsPhase10.move_deep
#print axioms OIT.UnifiedMetaphysicsPhase10.move_sym
#print axioms OIT.UnifiedMetaphysicsPhase10.flat_orbit
#print axioms OIT.UnifiedMetaphysicsPhase10.flat_base
#print axioms OIT.UnifiedMetaphysicsPhase10.deep_participation_sound
#print axioms OIT.UnifiedMetaphysicsPhase10.deep_participation_universal
#print axioms OIT.UnifiedMetaphysicsPhase10.deep_participation_total
#print axioms OIT.UnifiedMetaphysicsPhase10.deep_actualization
#print axioms OIT.UnifiedMetaphysicsPhase10.deep_wellFounded
#print axioms OIT.UnifiedMetaphysicsPhase10.deep_no_regress
#print axioms OIT.UnifiedMetaphysicsPhase10.deep_indiscernible
#print axioms OIT.UnifiedMetaphysicsPhase10.rootMap_injective
#print axioms OIT.UnifiedMetaphysicsPhase10.rootMap_surjective
#print axioms OIT.UnifiedMetaphysicsPhase10.single_unique
#print axioms OIT.UnifiedMetaphysicsPhase10.twin_not_unique
#print axioms OIT.UnifiedMetaphysicsPhase10.family_expanded
#print axioms OIT.UnifiedMetaphysicsPhase10.exact_derived
#print axioms OIT.UnifiedMetaphysicsPhase10.arbitrary_cardinality_exact_derived
#print axioms OIT.UnifiedMetaphysicsPhase10.uniqueness_independent_fixed_derived
#print axioms OIT.UnifiedMetaphysicsPhase10.expanded_cross_edge
#print axioms OIT.UnifiedMetaphysicsPhase10.expanded_no_incoming
#print axioms OIT.UnifiedMetaphysicsPhase10.merge_injective
#print axioms OIT.UnifiedMetaphysicsPhase10.merge_surjective
#print axioms OIT.UnifiedMetaphysicsPhase10.merge_esse
#print axioms OIT.UnifiedMetaphysicsPhase10.merge_relation
#print axioms OIT.UnifiedMetaphysicsPhase10.expanded_reduct_decomposition
#print axioms OIT.UnifiedMetaphysicsPhase10.realized_relation_necessary
#print axioms OIT.UnifiedMetaphysicsPhase10.exact_realizability_iff
#print axioms OIT.UnifiedMetaphysicsPhase10.rootEquiv
#eval Lean.versionString

/- Phase XI: pair-specific fact codes, unique terminal grounds, equivariance,
   and the boundary between joint symmetry and qualitative substitution.
   The fact sort is separate from the object domain. Codes are ordered pairs;
   a code alone does not assert the corresponding difference. No claim of
   independent metaphysical explanation follows from this construction. -/
namespace OIT.UnifiedMetaphysicsPhase11
open OIT
open OIT.ThomisticAudit (AtMostOne ExactlyOne)
open OIT.IdentityGroundingAudit (IdentityDemand DifferenceFacts)
open OIT.GroundingAdequacyAudit (GroundSound GroundTotal EqualProfiles ProfileInvariant)
open OIT.IndividuationAudit (ClosedDemand)
open OIT.UnifiedMetaphysicsPhase5 (ExpandedBase)
open OIT.UnifiedMetaphysicsPhase10 (Domain deep esse witness ExactDerived)

abbrev Fact (X : Type) := (X × X) ⊕ (X × X)
def token {X : Type} (x y : X) : Fact X := Sum.inr (x,y)
def primitive {X : Type} (x y : X) : Fact X := Sum.inl (x,y)
def Diff {X : Type} (E : X → Prop) (x y : X) : Prop := E x ∧ E y ∧ x ≠ y

def factRel {X : Type} (E : X → Prop) : Fact X → Fact X → Prop
  | Sum.inl p, Sum.inr q => p = q ∧ Diff E q.1 q.2
  | _, _ => False

abbrev factModel {X : Type} (E : X → Prop) : Model where
  D := Fact X
  R := factRel E
  sphere := fun _ => True
  marker := fun d => ∃ x y, Diff E x y ∧ token x y = d

def G {X : Type} (E : X → Prop) (g : Fact X) (x y : X) : Prop :=
  factRel E g (token x y)

theorem token_injective {X : Type} : Function.Injective (fun p : X × X => token p.1 p.2) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  exact Sum.inr.inj h

theorem primitive_injective {X : Type} : Function.Injective (fun p : X × X => primitive p.1 p.2) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  exact Sum.inl.inj h

theorem primitive_ne_token {X : Type} (x y u v : X) : primitive x y ≠ token u v := by
  intro h; cases h

theorem fact_irrefl {X : Type} (E : X → Prop) (g : Fact X) : ¬ factRel E g g := by
  cases g <;> exact fun h => h

theorem fact_no_two_edges {X : Type} (E : X → Prop) (g h k : Fact X)
    (h₁ : factRel E g h) (h₂ : factRel E h k) : False := by
  cases h with
  | inl p => cases g <;> exact h₁
  | inr p => cases k <;> exact h₂

theorem fact_skeleton {X : Type} (E : X → Prop) (a : X) : Skeleton (factModel E) := by
  exact ⟨fact_irrefl E,fun g h k h₁ h₂ => (fact_no_two_edges E g h k h₁ h₂).elim,
    fun _ _ _ => ⟨True.intro,True.intro⟩,⟨primitive a a,True.intro⟩⟩

theorem primitive_terminal {X : Type} (E : X → Prop) (x y : X) : ¬ Derived (factModel E) (primitive x y) := by
  rintro ⟨g,hg⟩
  cases g <;> exact hg

theorem fact_wellFounded {X : Type} (E : X → Prop) : WellFounded (factModel E).R := by
  constructor
  intro g
  refine Acc.intro g ?_
  intro h hh
  refine Acc.intro h ?_
  intro k hk
  exact (fact_no_two_edges E k h g hk hh).elim

theorem fact_no_regress {X : Type} (E : X → Prop) : ¬ Extension.HasRegress (factModel E) := by
  rintro ⟨f,hf⟩
  exact fact_no_two_edges E (f 2) (f 1) (f 0) (hf 1) (hf 0)

theorem ground_iff {X : Type} (E : X → Prop) (g : Fact X) (x y : X) :
    G E g x y ↔ g = primitive x y ∧ Diff E x y := by
  cases g with
  | inl p =>
    constructor
    · intro h
      change p = (x,y) ∧ Diff E x y at h
      exact ⟨congrArg Sum.inl h.1,h.2⟩
    · intro h
      exact ⟨Sum.inl.inj h.1,h.2⟩
  | inr p =>
    constructor
    · intro h; exact h.elim
    · intro h; cases h.1

theorem ground_sound {X : Type} (E : X → Prop) : GroundSound E (G E) := by
  intro g x y h
  exact ((ground_iff E g x y).1 h).2

theorem ground_total {X : Type} (E : X → Prop) : GroundTotal E (G E) := by
  intro x y hx hy hne
  exact ⟨primitive x y,(ground_iff E _ _ _).2 ⟨rfl,hx,hy,hne⟩⟩

theorem identity_demand {X : Type} (E : X → Prop) : IdentityDemand (factModel E) E token (G E) := by
  intro x y hx hy hne
  obtain ⟨g,hg⟩ := ground_total E x y hx hy hne
  exact ⟨g,hg,hg⟩

theorem ground_unique_terminal {X : Type} (E : X → Prop) (x y : X) (hx : E x) (hy : E y) (hne : x ≠ y) :
    ∃ g, G E g x y ∧ ¬ Derived (factModel E) g ∧ ∀ h, G E h x y → h = g := by
  refine ⟨primitive x y,(ground_iff E _ _ _).2 ⟨rfl,hx,hy,hne⟩,primitive_terminal E x y,?_⟩
  intro h hh
  exact ((ground_iff E h x y).1 hh).1

theorem difference_derived_iff {X : Type} (E : X → Prop) (x y : X) :
    Derived (factModel E) (token x y) ↔ Diff E x y := by
  constructor
  · rintro ⟨g,hg⟩
    exact ground_sound E g x y hg
  · intro h
    exact ⟨primitive x y,(ground_iff E _ _ _).2 ⟨rfl,h⟩⟩

theorem ground_outside_difference {X : Type} (E : X → Prop) (g : Fact X) (x y : X) (hg : G E g x y) :
    ¬ DifferenceFacts (factModel E) E token g := by
  intro hd
  obtain ⟨u,v,hu,hv,hne,ht⟩ := hd
  have he := ((ground_iff E g x y).1 hg).1
  exact primitive_ne_token x y u v (he.symm.trans ht.symm)

theorem fact_basis_if_plural {X : Type} (E : X → Prop) (x y : X) (h : Diff E x y) : Basis (factModel E) := by
  refine ⟨fact_skeleton E x,⟨token x y,x,y,h,rfl⟩,?_⟩
  rintro d ⟨u,v,huv,he⟩
  exact he ▸ (difference_derived_iff E u v).2 huv

-- Equivariance, not invariance under independent substitution.
def pairMove {X : Type} (s : X → X) (p : X × X) : X × X := (s p.1,s p.2)
def factMove {X : Type} (s : X → X) : Fact X → Fact X
  | Sum.inl p => Sum.inl (pairMove s p)
  | Sum.inr p => Sum.inr (pairMove s p)

theorem pairMove_injective {X : Type} (s : X → X) (hi : Function.Injective s) : Function.Injective (pairMove s) := by
  intro p q h
  exact Prod.ext (hi (congrArg Prod.fst h)) (hi (congrArg Prod.snd h))

theorem factMove_injective {X : Type} (s : X → X) (hi : Function.Injective s) : Function.Injective (factMove s) := by
  intro g h he
  cases g with
  | inl p =>
    cases h with
    | inl q => exact congrArg Sum.inl (pairMove_injective s hi (Sum.inl.inj he))
    | inr q => cases he
  | inr p =>
    cases h with
    | inl q => cases he
    | inr q => exact congrArg Sum.inr (pairMove_injective s hi (Sum.inr.inj he))

theorem factMove_surjective {X : Type} (s : X → X) (hs : Function.Surjective s) : Function.Surjective (factMove s) := by
  intro g
  cases g with
  | inl p =>
    obtain ⟨x,hx⟩ := hs p.1
    obtain ⟨y,hy⟩ := hs p.2
    exact ⟨Sum.inl (x,y),congrArg Sum.inl (Prod.ext hx hy)⟩
  | inr p =>
    obtain ⟨x,hx⟩ := hs p.1
    obtain ⟨y,hy⟩ := hs p.2
    exact ⟨Sum.inr (x,y),congrArg Sum.inr (Prod.ext hx hy)⟩

theorem diff_invariant {X : Type} (E : X → Prop) (s : X → X) (hi : Function.Injective s)
    (he : ∀ x, E x ↔ E (s x)) (x y : X) : Diff E x y ↔ Diff E (s x) (s y) := by
  constructor
  · rintro ⟨hx,hy,hn⟩
    exact ⟨(he x).1 hx,(he y).1 hy,fun h => hn (hi h)⟩
  · rintro ⟨hx,hy,hn⟩
    exact ⟨(he x).2 hx,(he y).2 hy,fun h => hn (congrArg s h)⟩

theorem factMove_rel {X : Type} (E : X → Prop) (s : X → X) (hi : Function.Injective s)
    (he : ∀ x, E x ↔ E (s x)) (g h : Fact X) :
    factRel E g h ↔ factRel E (factMove s g) (factMove s h) := by
  cases g with
  | inr p => cases h <;> exact Iff.rfl
  | inl p =>
    cases h with
    | inl q => exact Iff.rfl
    | inr q =>
      change (p = q ∧ Diff E q.1 q.2) ↔
        (pairMove s p = pairMove s q ∧ Diff E (s q.1) (s q.2))
      exact ⟨fun h => ⟨congrArg (pairMove s) h.1,(diff_invariant E s hi he _ _).1 h.2⟩,
        fun h => ⟨pairMove_injective s hi h.1,(diff_invariant E s hi he _ _).2 h.2⟩⟩

theorem factMove_token {X : Type} (s : X → X) (x y : X) :
    factMove s (token x y) = token (s x) (s y) := rfl

theorem factMove_primitive {X : Type} (s : X → X) (x y : X) :
    factMove s (primitive x y) = primitive (s x) (s y) := rfl

theorem factMove_ground {X : Type} (E : X → Prop) (s : X → X) (hi : Function.Injective s)
    (he : ∀ x, E x ↔ E (s x)) (g : Fact X) (x y : X) :
    G E g x y ↔ G E (factMove s g) (s x) (s y) :=
  factMove_rel E s hi he g (token x y)

-- A generic stronger fact-layer requirement; no fixed witness is assumed.
structure FactBase (m : Model) (E : m.D → Prop) (f : Model)
    (δ : m.D → m.D → f.D) (W : f.D → m.D → m.D → Prop) : Prop where
  skeleton : Skeleton f
  wf : WellFounded f.R
  noRegress : ¬ Extension.HasRegress f
  injectiveToken : Function.Injective (fun p : m.D × m.D => δ p.1 p.2)
  sound : GroundSound E W
  demand : IdentityDemand f E δ W
  exactEdge : ∀ g x y, f.R g (δ x y) ↔ W g x y
  uniqueTerminal : ∀ x y, E x → E y → x ≠ y →
    ∃ g, W g x y ∧ ¬ Derived f g ∧ ∀ h, W h x y → h = g
  outside : ∀ g x y, W g x y → ¬ DifferenceFacts f E δ g
  equivariant : ∀ s : m.D → m.D, Function.Bijective s → (∀ x, E x ↔ E (s x)) →
    ∃ t : f.D → f.D, Function.Bijective t ∧ (∀ g h, f.R g h ↔ f.R (t g) (t h)) ∧
      (∀ x y, t (δ x y) = δ (s x) (s y)) ∧
      ∀ g x y, W g x y ↔ W (t g) (s x) (s y)

theorem canonical_fact_base (m : Model) (E : m.D → Prop) (a : m.D) :
    FactBase m E (factModel E) token (G E) := by
  refine ⟨fact_skeleton E a,fact_wellFounded E,fact_no_regress E,token_injective,
    ground_sound E,identity_demand E,fun _ _ _ => Iff.rfl,ground_unique_terminal E,
    ground_outside_difference E,?_⟩
  intro s hs he
  exact ⟨factMove s,⟨factMove_injective s hs.1,factMove_surjective s hs.2⟩,
    factMove_rel E s hs.1 he,factMove_token s,factMove_ground E s hs.1 he⟩

-- Even allowing the witness to change does not rescue independent
-- substitution at the aggregate existence-of-witness level.
def AggregateInvariant {X Y F : Type} (q : X → Y) (W : F → X → X → Prop) : Prop :=
  ∀ x x' y y', q x = q x' → q y = q y' → ((∃ g, W g x y) ↔ ∃ g, W g x' y')

theorem aggregate_invariant_implies_unique (m : Model) (E : m.D → Prop) {Y F : Type}
    (q : m.D → Y) (W : F → m.D → m.D → Prop) (hs : GroundSound E W) (ht : GroundTotal E W)
    (he : EqualProfiles E q) (ha : AggregateInvariant q W) : AtMostOne m E := by
  classical
  intro x y hx hy
  by_contra hn
  obtain ⟨g,hg⟩ := (ha x x y x rfl (he y x hy hx)).1 (ht x y hx hy hn)
  exact (hs g x x hg).2.2 rfl

theorem unique_implies_aggregate (m : Model) (E : m.D → Prop) {Y F : Type}
    (q : m.D → Y) (W : F → m.D → m.D → Prop) (hs : GroundSound E W)
    (hu : AtMostOne m E) : AggregateInvariant q W := by
  intro x x' y y' _ _
  constructor
  · rintro ⟨g,hg⟩
    obtain ⟨hx,hy,hn⟩ := hs g x y hg
    exact (hn (hu x y hx hy)).elim
  · rintro ⟨g,hg⟩
    obtain ⟨hx,hy,hn⟩ := hs g x' y' hg
    exact (hn (hu x' y' hx hy)).elim

theorem aggregate_iff_unique (m : Model) (E : m.D → Prop) {Y F : Type}
    (q : m.D → Y) (W : F → m.D → m.D → Prop) (hs : GroundSound E W) (ht : GroundTotal E W)
    (he : EqualProfiles E q) : AggregateInvariant q W ↔ AtMostOne m E :=
  ⟨aggregate_invariant_implies_unique m E q W hs ht he,unique_implies_aggregate m E q W hs⟩

theorem closed_demand_iff_unique (m : Model) (E : m.D → Prop) (f : Model)
    (δ : m.D → m.D → f.D) (W : f.D → m.D → m.D → Prop) (h : FactBase m E f δ W) :
    ClosedDemand f (DifferenceFacts f E δ) ↔ AtMostOne m E := by
  constructor
  · intro hc x y hx hy
    exact IdentityGroundingAudit.closed_identity_demand_unique f E δ h.wf hc x y hx hy
  · intro hu d hd
    obtain ⟨x,y,hx,hy,hn,he⟩ := hd
    exact (hn (hu x y hx hy)).elim

-- A different primitive code for every actual ordered difference.
theorem different_pairs_different_grounds {X : Type} (E : X → Prop) (x y u v : X)
    (h : (x,y) ≠ (u,v)) (g k : Fact X) (hg : G E g x y) (hk : G E k u v) : g ≠ k := by
  intro he
  have h₁ := ((ground_iff E g x y).1 hg).1
  have h₂ := ((ground_iff E k u v).1 hk).1
  exact h (Sum.inl.inj (h₁.symm.trans (he.trans h₂)))

variable {Y : Type} (S : Y → Y → Prop)

theorem arbitrary_cardinality_strict_facts (X : Type) (hX : Nonempty X) (hY : Nonempty Y)
    (hi : ∀ y, ¬ S y y) (ht : ∀ u v w, S u v → S v w → S u w) (hw : WellFounded S) :
    ∃ (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop)
      (f : Model) (δ : m.D → m.D → f.D) (W : f.D → m.D → m.D → Prop),
      ExpandedBase m E H ∧ ExactDerived m E S ∧ FactBase m E f δ W ∧
        Nonempty (X ≃ {x : m.D // E x}) := by
  obtain ⟨a⟩ := hX
  obtain ⟨b⟩ := hY
  let m := deep X S
  let E : m.D → Prop := @esse X Y
  exact ⟨m,E,witness X Y,factModel E,token,G E,
    UnifiedMetaphysicsPhase10.family_expanded S a b hi ht hw,
    UnifiedMetaphysicsPhase10.exact_derived S X,canonical_fact_base m E (Sum.inl a),
    ⟨UnifiedMetaphysicsPhase10.rootEquiv X Y⟩⟩

def StrongRealization (m : Model) (E : m.D → Prop) : Prop :=
  ∃ (H : Bool → m.D → m.D → Prop) (f : Model)
    (δ : m.D → m.D → f.D) (W : f.D → m.D → m.D → Prop),
    ExpandedBase m E H ∧ FactBase m E f δ W

theorem family_strong (X : Type) (a : X) (b : Y) (hi : ∀ y, ¬ S y y)
    (ht : ∀ u v w, S u v → S v w → S u w) (hw : WellFounded S) :
    StrongRealization (deep X S) (@esse X Y) := by
  let E : (deep X S).D → Prop := @esse X Y
  exact ⟨witness X Y,factModel E,token,G E,
    UnifiedMetaphysicsPhase10.family_expanded S a b hi ht hw,
    canonical_fact_base (deep X S) E (Sum.inl a)⟩

theorem uniqueness_independent_strict_facts (hY : Nonempty Y)
    (hi : ∀ y, ¬ S y y) (ht : ∀ u v w, S u v → S v w → S u w) (hw : WellFounded S) :
    (∃ (m : Model) (E : m.D → Prop), StrongRealization m E ∧ ExactDerived m E S ∧ ExactlyOne m E) ∧
    (∃ (m : Model) (E : m.D → Prop), StrongRealization m E ∧ ExactDerived m E S ∧ ¬ ExactlyOne m E) := by
  obtain ⟨b⟩ := hY
  exact ⟨⟨deep Unit S,@esse Unit Y,family_strong S Unit () b hi ht hw,
    UnifiedMetaphysicsPhase10.exact_derived S Unit,UnifiedMetaphysicsPhase10.single_unique S⟩,
    ⟨deep Bool S,@esse Bool Y,family_strong S Bool false b hi ht hw,
    UnifiedMetaphysicsPhase10.exact_derived S Bool,UnifiedMetaphysicsPhase10.twin_not_unique S⟩⟩

-- Stronger fact requirements do not change the exact realizability condition.
theorem exact_realizability_strict_facts_iff (X : Type) (hX : Nonempty X) (hY : Nonempty Y) :
    (∃ (m : Model) (E : m.D → Prop), StrongRealization m E ∧ ExactDerived m E S ∧
      Nonempty (X ≃ {x : m.D // E x})) ↔
    ((∀ y, ¬ S y y) ∧ (∀ u v w, S u v → S v w → S u w) ∧ WellFounded S) := by
  constructor
  · rintro ⟨m,E,⟨H,f,δ,W,h,hf⟩,he,hc⟩
    exact UnifiedMetaphysicsPhase10.realized_relation_necessary S m E H h he
  · rintro ⟨hi,ht,hw⟩
    obtain ⟨m,E,H,f,δ,W,h,he,hf,hc⟩ := arbitrary_cardinality_strict_facts S X hX hY hi ht hw
    exact ⟨m,E,⟨H,f,δ,W,h,hf⟩,he,hc⟩

end OIT.UnifiedMetaphysicsPhase11

#print axioms OIT.UnifiedMetaphysicsPhase11.token_injective
#print axioms OIT.UnifiedMetaphysicsPhase11.primitive_injective
#print axioms OIT.UnifiedMetaphysicsPhase11.primitive_ne_token
#print axioms OIT.UnifiedMetaphysicsPhase11.fact_irrefl
#print axioms OIT.UnifiedMetaphysicsPhase11.fact_no_two_edges
#print axioms OIT.UnifiedMetaphysicsPhase11.fact_skeleton
#print axioms OIT.UnifiedMetaphysicsPhase11.primitive_terminal
#print axioms OIT.UnifiedMetaphysicsPhase11.fact_wellFounded
#print axioms OIT.UnifiedMetaphysicsPhase11.fact_no_regress
#print axioms OIT.UnifiedMetaphysicsPhase11.ground_iff
#print axioms OIT.UnifiedMetaphysicsPhase11.ground_sound
#print axioms OIT.UnifiedMetaphysicsPhase11.ground_total
#print axioms OIT.UnifiedMetaphysicsPhase11.identity_demand
#print axioms OIT.UnifiedMetaphysicsPhase11.ground_unique_terminal
#print axioms OIT.UnifiedMetaphysicsPhase11.difference_derived_iff
#print axioms OIT.UnifiedMetaphysicsPhase11.ground_outside_difference
#print axioms OIT.UnifiedMetaphysicsPhase11.fact_basis_if_plural
#print axioms OIT.UnifiedMetaphysicsPhase11.pairMove_injective
#print axioms OIT.UnifiedMetaphysicsPhase11.factMove_injective
#print axioms OIT.UnifiedMetaphysicsPhase11.factMove_surjective
#print axioms OIT.UnifiedMetaphysicsPhase11.diff_invariant
#print axioms OIT.UnifiedMetaphysicsPhase11.factMove_rel
#print axioms OIT.UnifiedMetaphysicsPhase11.factMove_token
#print axioms OIT.UnifiedMetaphysicsPhase11.factMove_primitive
#print axioms OIT.UnifiedMetaphysicsPhase11.factMove_ground
#print axioms OIT.UnifiedMetaphysicsPhase11.canonical_fact_base
#print axioms OIT.UnifiedMetaphysicsPhase11.aggregate_invariant_implies_unique
#print axioms OIT.UnifiedMetaphysicsPhase11.unique_implies_aggregate
#print axioms OIT.UnifiedMetaphysicsPhase11.aggregate_iff_unique
#print axioms OIT.UnifiedMetaphysicsPhase11.closed_demand_iff_unique
#print axioms OIT.UnifiedMetaphysicsPhase11.different_pairs_different_grounds
#print axioms OIT.UnifiedMetaphysicsPhase11.arbitrary_cardinality_strict_facts
#print axioms OIT.UnifiedMetaphysicsPhase11.family_strong
#print axioms OIT.UnifiedMetaphysicsPhase11.uniqueness_independent_strict_facts
#print axioms OIT.UnifiedMetaphysicsPhase11.exact_realizability_strict_facts_iff
#eval Lean.versionString

/- Phase XII: syntactically separate primitive incidence vs intrinsic
   qualitative separation. A primitive relation is an input, not defined
   from identity. Soundness + totality constrain its extension; neither
   the separate symbol nor an acyclic fact graph proves explanatory
   independence in a metaphysical sense. -/
namespace OIT.UnifiedMetaphysicsPhase12
open OIT
open OIT.ThomisticAudit (AtMostOne ExactlyOne)
open OIT.GroundingAdequacyAudit (GroundSound GroundTotal EqualProfiles)
open OIT.UnifiedMetaphysicsPhase5 (ExpandedBase)
open OIT.UnifiedMetaphysicsPhase10 (Domain deep esse witness ExactDerived)
open OIT.UnifiedMetaphysicsPhase11 (Fact token primitive Diff FactBase)
open OIT.StructuralIndiscernibilityAudit (SFormula Scoped SEval)

-- No E or inequality test occurs in these incidence definitions.
def incidence {X : Type} (K : X → X → Prop) : Fact X → Fact X → Prop
  | Sum.inl p, Sum.inr q => p = q ∧ K q.1 q.2
  | _, _ => False

abbrev factFrom {X : Type} (K : X → X → Prop) : Model where
  D := Fact X
  R := incidence K
  sphere := fun _ => True
  marker := fun d => ∃ x y, K x y ∧ token x y = d

def WFrom {X : Type} (K : X → X → Prop) (g : Fact X) (x y : X) : Prop :=
  incidence K g (token x y)

def ExactIncidence {X : Type} (E : X → Prop) (K : X → X → Prop) : Prop :=
  ∀ x y, K x y ↔ Diff E x y

theorem incidence_witness {X : Type} (K : X → X → Prop) (g : Fact X) (x y : X) :
    WFrom K g x y ↔ g = primitive x y ∧ K x y := by
  cases g with
  | inl p =>
    constructor
    · intro h
      change p = (x,y) ∧ K x y at h
      exact ⟨congrArg Sum.inl h.1,h.2⟩
    · intro h
      exact ⟨Sum.inl.inj h.1,h.2⟩
  | inr p =>
    constructor
    · intro h; exact h.elim
    · intro h; cases h.1

theorem aggregate_incidence {X : Type} (K : X → X → Prop) (x y : X) :
    (∃ g, WFrom K g x y) ↔ K x y := by
  constructor
  · rintro ⟨g,hg⟩; exact ((incidence_witness K g x y).1 hg).2
  · intro h; exact ⟨primitive x y,(incidence_witness K _ _ _).2 ⟨rfl,h⟩⟩

theorem sound_iff {X : Type} (E : X → Prop) (K : X → X → Prop) :
    GroundSound E (WFrom K) ↔ ∀ x y, K x y → Diff E x y := by
  constructor
  · intro hs x y hk
    obtain ⟨g,hg⟩ := (aggregate_incidence K x y).2 hk
    exact hs g x y hg
  · intro h g x y hg
    exact h x y ((incidence_witness K g x y).1 hg).2

theorem total_iff {X : Type} (E : X → Prop) (K : X → X → Prop) :
    GroundTotal E (WFrom K) ↔ ∀ x y, Diff E x y → K x y := by
  constructor
  · intro ht x y h
    exact (aggregate_incidence K x y).1 (ht x y h.1 h.2.1 h.2.2)
  · intro h x y hx hy hn
    exact (aggregate_incidence K x y).2 (h x y ⟨hx,hy,hn⟩)

theorem exact_iff_sound_total {X : Type} (E : X → Prop) (K : X → X → Prop) :
    ExactIncidence E K ↔ GroundSound E (WFrom K) ∧ GroundTotal E (WFrom K) := by
  constructor
  · intro h
    exact ⟨(sound_iff E K).2 (fun x y => (h x y).1),
      (total_iff E K).2 (fun x y => (h x y).2)⟩
  · rintro ⟨hs,ht⟩ x y
    exact ⟨(sound_iff E K).1 hs x y,(total_iff E K).1 ht x y⟩

theorem exact_extension {X : Type} (E : X → Prop) (K : X → X → Prop)
    (h : ExactIncidence E K) : K = Diff E := by
  funext x y
  exact propext (h x y)

theorem exact_fact_base (m : Model) (E : m.D → Prop) (K : m.D → m.D → Prop)
    (a : m.D) (h : ExactIncidence E K) : FactBase m E (factFrom K) token (WFrom K) := by
  have he := exact_extension E K h
  subst K
  exact UnifiedMetaphysicsPhase11.canonical_fact_base m E a

theorem sound_total_determine_incidence {X : Type} (E : X → Prop) (K L : X → X → Prop)
    (hk : GroundSound E (WFrom K) ∧ GroundTotal E (WFrom K))
    (hl : GroundSound E (WFrom L) ∧ GroundTotal E (WFrom L)) : K = L := by
  exact (exact_extension E K ((exact_iff_sound_total E K).2 hk)).trans
    (exact_extension E L ((exact_iff_sound_total E L).2 hl)).symm

-- Acyclicity alone does not distinguish true and false incidence tables.
theorem incidence_no_two_edges {X : Type} (K : X → X → Prop) (g h k : Fact X)
    (h₁ : incidence K g h) (h₂ : incidence K h k) : False := by
  cases h with
  | inl p => cases g <;> exact h₁
  | inr p => cases k <;> exact h₂

theorem incidence_wellFounded {X : Type} (K : X → X → Prop) : WellFounded (factFrom K).R := by
  constructor
  intro g
  refine Acc.intro g ?_
  intro h hh
  refine Acc.intro h ?_
  intro k hk
  exact (incidence_no_two_edges K k h g hk hh).elim

theorem empty_sound {X : Type} (E : X → Prop) : GroundSound E (WFrom (fun _ _ : X => False)) := by
  apply (sound_iff E _).2
  intro x y h; exact h.elim

theorem empty_not_total {X : Type} (E : X → Prop) (x y : X) (hx : E x) (hy : E y) (hn : x ≠ y) :
    ¬ GroundTotal E (WFrom (fun _ _ : X => False)) := by
  intro h
  exact (total_iff E _).1 h x y ⟨hx,hy,hn⟩

theorem universal_total {X : Type} (E : X → Prop) : GroundTotal E (WFrom (fun _ _ : X => True)) := by
  exact (total_iff E _).2 (fun _ _ _ => True.intro)

theorem universal_not_sound {X : Type} (E : X → Prop) (x : X) :
    ¬ GroundSound E (WFrom (fun _ _ : X => True)) := by
  intro h
  exact ((sound_iff E _).1 h x x True.intro).2.2 rfl

theorem acyclic_does_not_supply_adequacy {X : Type} (E : X → Prop) (x y : X)
    (hx : E x) (hy : E y) (hn : x ≠ y) :
    (WellFounded (factFrom (fun _ _ : X => False)).R ∧ GroundSound E (WFrom (fun _ _ : X => False)) ∧
      ¬ GroundTotal E (WFrom (fun _ _ : X => False))) ∧
    (WellFounded (factFrom (fun _ _ : X => True)).R ∧ GroundTotal E (WFrom (fun _ _ : X => True)) ∧
      ¬ GroundSound E (WFrom (fun _ _ : X => True))) :=
  ⟨⟨incidence_wellFounded _,empty_sound E,empty_not_total E x y hx hy hn⟩,
   ⟨incidence_wellFounded _,universal_total E,universal_not_sound E x⟩⟩

-- Weak transfer on distinct root pairs never tests a diagonal.
def OffDiagonalTransfer {X Y : Type} (E : X → Prop) (q : X → Y) (K : X → X → Prop) : Prop :=
  ∀ x y u v, E x → E y → E u → E v → x ≠ y → u ≠ v →
    q x = q u → q y = q v → (K x y ↔ K u v)

theorem off_diagonal_transfer {X Y : Type} (E : X → Prop) (q : X → Y) (K : X → X → Prop)
    (h : ExactIncidence E K) : OffDiagonalTransfer E q K := by
  intro x y u v hx hy hu hv hn hm _ _
  exact ⟨fun _ => (h u v).2 ⟨hu,hv,hm⟩,fun _ => (h x y).2 ⟨hx,hy,hn⟩⟩

-- Only forward transfer onto a diagonal is needed for the obstruction.
def DiagonalTransfer {X Y : Type} (E : X → Prop) (q : X → Y) (K : X → X → Prop) : Prop :=
  ∀ x y, E x → E y → q x = q y → K x y → K x x

theorem diagonal_transfer_iff_unique (m : Model) (E : m.D → Prop) {Y : Type}
    (q : m.D → Y) (K : m.D → m.D → Prop) (he : EqualProfiles E q) (h : ExactIncidence E K) :
    DiagonalTransfer E q K ↔ AtMostOne m E := by
  classical
  constructor
  · intro hd x y hx hy
    by_contra hn
    have hk := (h x y).2 ⟨hx,hy,hn⟩
    exact ((h x x).1 (hd x y hx hy (he x y hx hy) hk)).2.2 rfl
  · intro hu x y hx hy _ hk
    exact (((h x y).1 hk).2.2 (hu x y hx hy)).elim

-- Intrinsic witnesses must separate unary qualitative features.
def IntrinsicWitness {X F : Type} (A : F → X → Prop) (g : F) (x y : X) : Prop :=
  (A g x ∧ ¬ A g y) ∨ (A g y ∧ ¬ A g x)

def IntrinsicAdequacy {X F : Type} (E : X → Prop) (A : F → X → Prop) : Prop :=
  ∀ x y, E x → E y → x ≠ y → ∃ g, IntrinsicWitness A g x y

theorem intrinsic_no_witness {X F : Type} (A : F → X → Prop) (x y : X)
    (h : ∀ g, A g x ↔ A g y) (g : F) : ¬ IntrinsicWitness A g x y := by
  rintro (⟨hx,hn⟩ | ⟨hy,hn⟩)
  · exact hn ((h g).1 hx)
  · exact hn ((h g).2 hy)

theorem intrinsic_adequacy_iff_unique (m : Model) (E : m.D → Prop) {F : Type} (A : F → m.D → Prop)
    (he : ∀ x y, E x → E y → ∀ g, A g x ↔ A g y) :
    IntrinsicAdequacy E A ↔ AtMostOne m E := by
  classical
  constructor
  · intro ha x y hx hy
    by_contra hn
    obtain ⟨g,hg⟩ := ha x y hx hy hn
    exact intrinsic_no_witness A x y (he x y hx hy) g hg
  · intro hu x y hx hy hn
    exact (hn (hu x y hx hy)).elim

-- The same result for all parameter-free unary formulas in the actual
-- Phase V expanded reduct, rather than a manually selected feature list.
def UnaryFeature (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop)
    (f : SFormula (Bool → Prop) (Option Bool)) (x : m.D) : Prop :=
  Scoped 1 f ∧ SEval (UnifiedMetaphysicsPhase2.unary m E)
    (UnifiedMetaphysicsPhase2.binary m H) (fun _ => x) f

theorem unary_features_equal (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop)
    (h : ExpandedBase m E H) (x y : m.D) (hx : E x) (hy : E y)
    (f : SFormula (Bool → Prop) (Option Bool)) :
    UnaryFeature m E H f x ↔ UnaryFeature m E H f y := by
  constructor
  · rintro ⟨hf,he⟩
    exact ⟨hf,(h.indiscernible x y hx hy f hf (fun _ => x) (fun _ => y) rfl rfl).1 he⟩
  · rintro ⟨hf,he⟩
    exact ⟨hf,(h.indiscernible x y hx hy f hf (fun _ => x) (fun _ => y) rfl rfl).2 he⟩

theorem formula_adequacy_iff_unique (m : Model) (E : m.D → Prop) (H : Bool → m.D → m.D → Prop)
    (h : ExpandedBase m E H) : IntrinsicAdequacy E (UnaryFeature m E H) ↔ AtMostOne m E :=
  intrinsic_adequacy_iff_unique m E (UnaryFeature m E H) (unary_features_equal m E H h)

-- Explicit truth tables: no call to Diff, E, or inequality in the tables.
def twinTable {Y : Type} : Domain Bool Y → Domain Bool Y → Prop
  | Sum.inl false, Sum.inl true => True
  | Sum.inl true, Sum.inl false => True
  | _, _ => False

def singleTable {Y : Type} : Domain Unit Y → Domain Unit Y → Prop := fun _ _ => False

theorem twin_table_exact (Y : Type) : ExactIncidence (@esse Bool Y) (@twinTable Y) := by
  intro x y
  cases x with
  | inl a =>
    cases y with
    | inl b => cases a <;> cases b <;> simp [twinTable,Diff,esse]
    | inr b => cases a <;> simp [twinTable,Diff,esse]
  | inr a =>
    cases y with
    | inl b => cases b <;> simp [twinTable,Diff,esse]
    | inr b => simp [twinTable,Diff,esse]

theorem single_table_exact (Y : Type) : ExactIncidence (@esse Unit Y) (@singleTable Y) := by
  intro x y
  cases x with
  | inl a =>
    cases y with
    | inl b => cases a; cases b; simp [singleTable,Diff,esse]
    | inr b => simp [singleTable,Diff,esse]
  | inr a => cases y <;> simp [singleTable,Diff,esse]

theorem twin_table_nonempty (Y : Type) : ∃ x y : Domain Bool Y, twinTable x y :=
  ⟨Sum.inl false,Sum.inl true,True.intro⟩

theorem twin_table_fact_base {Y : Type} (S : Y → Y → Prop) :
    FactBase (deep Bool S) (@esse Bool Y) (factFrom (@twinTable Y)) token (WFrom (@twinTable Y)) :=
  exact_fact_base (deep Bool S) (@esse Bool Y) (@twinTable Y) (Sum.inl false) (twin_table_exact Y)

theorem single_table_fact_base {Y : Type} (S : Y → Y → Prop) :
    FactBase (deep Unit S) (@esse Unit Y) (factFrom (@singleTable Y)) token (WFrom (@singleTable Y)) :=
  exact_fact_base (deep Unit S) (@esse Unit Y) (@singleTable Y) (Sum.inl ()) (single_table_exact Y)

-- The base allows a primitive binary symbol with sound and total
-- incidence, but does not demand intrinsic unary separators.
def RelationalRealization (m : Model) (E : m.D → Prop) : Prop :=
  ∃ (H : Bool → m.D → m.D → Prop) (K : m.D → m.D → Prop),
    ExpandedBase m E H ∧ ExactIncidence E K ∧ FactBase m E (factFrom K) token (WFrom K)

theorem relational_realization_iff (m : Model) (E : m.D → Prop) :
    RelationalRealization m E ↔ UnifiedMetaphysicsPhase11.StrongRealization m E := by
  constructor
  · rintro ⟨H,K,h,hk,hf⟩
    exact ⟨H,factFrom K,token,WFrom K,h,hf⟩
  · rintro ⟨H,f,δ,W,h,hf⟩
    obtain ⟨a,ha⟩ := h.flatBase.existsE
    have hk : ExactIncidence E (Diff E) := fun _ _ => Iff.rfl
    exact ⟨H,Diff E,h,hk,exact_fact_base m E (Diff E) a hk⟩

variable {Y : Type} (S : Y → Y → Prop)

theorem single_relational (b : Y) (hi : ∀ y, ¬ S y y)
    (ht : ∀ u v w, S u v → S v w → S u w) (hw : WellFounded S) :
    RelationalRealization (deep Unit S) (@esse Unit Y) :=
  ⟨witness Unit Y,@singleTable Y,UnifiedMetaphysicsPhase10.family_expanded S () b hi ht hw,
    single_table_exact Y,single_table_fact_base S⟩

theorem twin_relational (b : Y) (hi : ∀ y, ¬ S y y)
    (ht : ∀ u v w, S u v → S v w → S u w) (hw : WellFounded S) :
    RelationalRealization (deep Bool S) (@esse Bool Y) :=
  ⟨witness Bool Y,@twinTable Y,UnifiedMetaphysicsPhase10.family_expanded S false b hi ht hw,
    twin_table_exact Y,twin_table_fact_base S⟩

theorem relational_uniqueness_independent (hY : Nonempty Y) (hi : ∀ y, ¬ S y y)
    (ht : ∀ u v w, S u v → S v w → S u w) (hw : WellFounded S) :
    (∃ (m : Model) (E : m.D → Prop), RelationalRealization m E ∧ ExactDerived m E S ∧ ExactlyOne m E) ∧
    (∃ (m : Model) (E : m.D → Prop), RelationalRealization m E ∧ ExactDerived m E S ∧ ¬ ExactlyOne m E) := by
  obtain ⟨b⟩ := hY
  exact ⟨⟨deep Unit S,@esse Unit Y,single_relational S b hi ht hw,
    UnifiedMetaphysicsPhase10.exact_derived S Unit,UnifiedMetaphysicsPhase10.single_unique S⟩,
    ⟨deep Bool S,@esse Bool Y,twin_relational S b hi ht hw,
    UnifiedMetaphysicsPhase10.exact_derived S Bool,UnifiedMetaphysicsPhase10.twin_not_unique S⟩⟩

theorem twin_relational_not_intrinsic (b : Y) (hi : ∀ y, ¬ S y y)
    (ht : ∀ u v w, S u v → S v w → S u w) (hw : WellFounded S) :
    RelationalRealization (deep Bool S) (@esse Bool Y) ∧
    ¬ IntrinsicAdequacy (@esse Bool Y) (UnaryFeature (deep Bool S) (@esse Bool Y) (witness Bool Y)) := by
  refine ⟨twin_relational S b hi ht hw,?_⟩
  intro h
  have hb := UnifiedMetaphysicsPhase10.family_expanded S false b hi ht hw
  have hu := (formula_adequacy_iff_unique (deep Bool S) (@esse Bool Y) (witness Bool Y) hb).1 h
  have he : (Sum.inl false : Domain Bool Y) = Sum.inl true := hu (Sum.inl false) (Sum.inl true) True.intro True.intro
  have hn : false = true := Sum.inl.inj he
  cases hn

theorem exact_realizability_relational_iff (X : Type) (hX : Nonempty X) (hY : Nonempty Y) :
    (∃ (m : Model) (E : m.D → Prop), RelationalRealization m E ∧ ExactDerived m E S ∧
      Nonempty (X ≃ {x : m.D // E x})) ↔
    ((∀ y, ¬ S y y) ∧ (∀ u v w, S u v → S v w → S u w) ∧ WellFounded S) := by
  constructor
  · rintro ⟨m,E,h,he,hc⟩
    exact (UnifiedMetaphysicsPhase11.exact_realizability_strict_facts_iff S X hX hY).1
      ⟨m,E,(relational_realization_iff m E).1 h,he,hc⟩
  · intro h
    obtain ⟨m,E,hr,he,hc⟩ := (UnifiedMetaphysicsPhase11.exact_realizability_strict_facts_iff S X hX hY).2 h
    exact ⟨m,E,(relational_realization_iff m E).2 hr,he,hc⟩

end OIT.UnifiedMetaphysicsPhase12

#print axioms OIT.UnifiedMetaphysicsPhase12.incidence_witness
#print axioms OIT.UnifiedMetaphysicsPhase12.aggregate_incidence
#print axioms OIT.UnifiedMetaphysicsPhase12.sound_iff
#print axioms OIT.UnifiedMetaphysicsPhase12.total_iff
#print axioms OIT.UnifiedMetaphysicsPhase12.exact_iff_sound_total
#print axioms OIT.UnifiedMetaphysicsPhase12.exact_extension
#print axioms OIT.UnifiedMetaphysicsPhase12.exact_fact_base
#print axioms OIT.UnifiedMetaphysicsPhase12.sound_total_determine_incidence
#print axioms OIT.UnifiedMetaphysicsPhase12.incidence_no_two_edges
#print axioms OIT.UnifiedMetaphysicsPhase12.incidence_wellFounded
#print axioms OIT.UnifiedMetaphysicsPhase12.empty_sound
#print axioms OIT.UnifiedMetaphysicsPhase12.empty_not_total
#print axioms OIT.UnifiedMetaphysicsPhase12.universal_total
#print axioms OIT.UnifiedMetaphysicsPhase12.universal_not_sound
#print axioms OIT.UnifiedMetaphysicsPhase12.acyclic_does_not_supply_adequacy
#print axioms OIT.UnifiedMetaphysicsPhase12.off_diagonal_transfer
#print axioms OIT.UnifiedMetaphysicsPhase12.diagonal_transfer_iff_unique
#print axioms OIT.UnifiedMetaphysicsPhase12.intrinsic_no_witness
#print axioms OIT.UnifiedMetaphysicsPhase12.intrinsic_adequacy_iff_unique
#print axioms OIT.UnifiedMetaphysicsPhase12.unary_features_equal
#print axioms OIT.UnifiedMetaphysicsPhase12.formula_adequacy_iff_unique
#print axioms OIT.UnifiedMetaphysicsPhase12.twin_table_exact
#print axioms OIT.UnifiedMetaphysicsPhase12.single_table_exact
#print axioms OIT.UnifiedMetaphysicsPhase12.twin_table_nonempty
#print axioms OIT.UnifiedMetaphysicsPhase12.twin_table_fact_base
#print axioms OIT.UnifiedMetaphysicsPhase12.single_table_fact_base
#print axioms OIT.UnifiedMetaphysicsPhase12.relational_realization_iff
#print axioms OIT.UnifiedMetaphysicsPhase12.single_relational
#print axioms OIT.UnifiedMetaphysicsPhase12.twin_relational
#print axioms OIT.UnifiedMetaphysicsPhase12.relational_uniqueness_independent
#print axioms OIT.UnifiedMetaphysicsPhase12.twin_relational_not_intrinsic
#print axioms OIT.UnifiedMetaphysicsPhase12.exact_realizability_relational_iff
#eval Lean.versionString

/- Phase XIII: restricted PSR, closure of demand, and arbitrary finite
   extensions of the explanatory layer. The latter are alternative fact
   layers, not instances of Phase XI's unique-incoming-terminal condition.
   No metaphysical adequacy follows solely from the interpretation of R. -/
namespace OIT.UnifiedMetaphysicsPhase13
open OIT
open OIT.ThomisticAudit (AtMostOne ExactlyOne)
open OIT.IndividuationAudit (LevelDemand ClosedDemand)
open OIT.IdentityGroundingAudit (DifferenceFacts)
open OIT.UnifiedMetaphysicsPhase11 (Fact token primitive Diff FactBase)
open OIT.UnifiedMetaphysicsPhase12 (ExactIncidence factFrom WFrom RelationalRealization)
open OIT.UnifiedMetaphysicsPhase10 (Domain deep esse ExactDerived)

-- All ancestors of a demanded fact are themselves subject to PSR.
def Hereditary (f : Model) (N : f.D → Prop) : Prop :=
  ∀ g d, N d → f.R g d → N g

theorem hereditary_closed (f : Model) (N : f.D → Prop)
    (hp : LevelDemand f N) (hh : Hereditary f N) : ClosedDemand f N := by
  intro d hd
  obtain ⟨g,hg⟩ := hp d hd
  exact ⟨g,hh g d hd hg,hg⟩

theorem closed_iff_empty (f : Model) (N : f.D → Prop) (hw : WellFounded f.R) :
    ClosedDemand f N ↔ ¬ ∃ d, N d := by
  constructor
  · intro hc hn
    exact IndividuationAudit.closed_demand_incompatible_wf f N hc hw hn
  · intro hn d hd
    exact (hn ⟨d,hd⟩).elim

theorem hereditary_psr_iff_empty (f : Model) (N : f.D → Prop) (hw : WellFounded f.R) :
    (LevelDemand f N ∧ Hereditary f N) ↔ ¬ ∃ d, N d := by
  constructor
  · rintro ⟨hp,hh⟩
    exact (closed_iff_empty f N hw).1 (hereditary_closed f N hp hh)
  · intro hn
    exact ⟨fun d hd => (hn ⟨d,hd⟩).elim,fun g d hd _ => (hn ⟨d,hd⟩).elim⟩

theorem psr_requires_exemption (f : Model) (N : f.D → Prop)
    (hs : Skeleton f) (hw : WellFounded f.R) (hp : LevelDemand f N) (d : f.D) (hd : N d) :
    ∃ g, ¬ N g ∧ ¬ Derived f g ∧ f.R g d :=
  IdentityGroundingAudit.demanded_terminal_outside f N hs hw hp d hd

-- A generic PSR demand must include each actual distinction token.
def CoversDifferences (m : Model) (E : m.D → Prop) (f : Model)
    (δ : m.D → m.D → f.D) (N : f.D → Prop) : Prop :=
  ∀ x y, Diff E x y → N (δ x y)

theorem hereditary_distinction_psr_unique (m : Model) (E : m.D → Prop) (f : Model)
    (δ : m.D → m.D → f.D) (N : f.D → Prop) (hw : WellFounded f.R)
    (hc : CoversDifferences m E f δ N) (hp : LevelDemand f N) (hh : Hereditary f N) : AtMostOne m E := by
  classical
  intro x y hx hy
  by_contra hn
  exact (hereditary_psr_iff_empty f N hw).1 ⟨hp,hh⟩ ⟨δ x y,hc x y ⟨hx,hy,hn⟩⟩

-- Requiring every actual reason to be explained rules out the strict
-- Phase XI fact architecture even without a separate regress argument.
def ReasonPSR (m : Model) (f : Model) (W : f.D → m.D → m.D → Prop) : Prop :=
  ∀ g x y, W g x y → Derived f g

theorem reason_psr_iff_unique (m : Model) (E : m.D → Prop) (f : Model)
    (δ : m.D → m.D → f.D) (W : f.D → m.D → m.D → Prop)
    (h : FactBase m E f δ W) : ReasonPSR m f W ↔ AtMostOne m E := by
  classical
  constructor
  · intro hp x y hx hy
    by_contra hn
    obtain ⟨g,hg,ht,_⟩ := h.uniqueTerminal x y hx hy hn
    exact ht (hp g x y hg)
  · intro hu g x y hg
    have hd := h.sound g x y hg
    exact (hd.2.2 (hu x y hd.1 hd.2.1)).elim

-- Distinguish actual incidence facts from unused codes in the domain.
def TokenDemand {X : Type} (K : X → X → Prop) (d : Fact X) : Prop :=
  ∃ x y, K x y ∧ token x y = d

def PrimitiveDemand {X : Type} (K : X → X → Prop) (d : Fact X) : Prop :=
  ∃ x y, K x y ∧ primitive x y = d

def ActiveDemand {X : Type} (K : X → X → Prop) (d : Fact X) : Prop :=
  TokenDemand K d ∨ PrimitiveDemand K d

theorem restricted_psr {X : Type} (K : X → X → Prop) : LevelDemand (factFrom K) (TokenDemand K) := by
  rintro d ⟨x,y,hk,rfl⟩
  exact ⟨primitive x y,(UnifiedMetaphysicsPhase12.incidence_witness K _ _ _).2 ⟨rfl,hk⟩⟩

theorem primitive_underived {X : Type} (K : X → X → Prop) (x y : X) :
    ¬ Derived (factFrom K) (primitive x y) := by
  rintro ⟨g,hg⟩
  cases g <;> exact hg

theorem primitive_not_token {X : Type} (K : X → X → Prop) (x y : X) :
    ¬ TokenDemand K (primitive x y) := by
  rintro ⟨u,v,_,h⟩
  exact UnifiedMetaphysicsPhase11.primitive_ne_token x y u v h.symm

theorem incidence_exempt_reason {X : Type} (K : X → X → Prop) (x y : X) (hk : K x y) :
    ∃ g, WFrom K g x y ∧ PrimitiveDemand K g ∧ ¬ TokenDemand K g ∧ ¬ Derived (factFrom K) g :=
  ⟨primitive x y,(UnifiedMetaphysicsPhase12.incidence_witness K _ _ _).2 ⟨rfl,hk⟩,
    ⟨x,y,hk,rfl⟩,primitive_not_token K x y,primitive_underived K x y⟩

theorem active_hereditary {X : Type} (K : X → X → Prop) : Hereditary (factFrom K) (ActiveDemand K) := by
  intro g d hd hg
  rcases hd with ⟨x,y,hk,rfl⟩ | ⟨x,y,hk,rfl⟩
  · have he := (UnifiedMetaphysicsPhase12.incidence_witness K g x y).1 hg
    exact Or.inr ⟨x,y,hk,he.1.symm⟩
  · exact (primitive_underived K x y ⟨g,hg⟩).elim

theorem primitive_psr_iff_empty {X : Type} (K : X → X → Prop) :
    LevelDemand (factFrom K) (PrimitiveDemand K) ↔ ¬ ∃ x y, K x y := by
  constructor
  · intro hp
    rintro ⟨x,y,hk⟩
    exact primitive_underived K x y (hp (primitive x y) ⟨x,y,hk,rfl⟩)
  · intro hn d hd
    obtain ⟨x,y,hk,_⟩ := hd
    exact (hn ⟨x,y,hk⟩).elim

theorem active_psr_iff_empty {X : Type} (K : X → X → Prop) :
    LevelDemand (factFrom K) (ActiveDemand K) ↔ ¬ ∃ x y, K x y := by
  constructor
  · intro hp
    exact (primitive_psr_iff_empty K).1 (fun d hd => hp d (Or.inr hd))
  · intro hn d hd
    rcases hd with hd | hd
    · exact restricted_psr K d hd
    · exact (primitive_psr_iff_empty K).2 hn d hd

theorem empty_incidence_iff_unique (m : Model) (E : m.D → Prop) (K : m.D → m.D → Prop)
    (hk : ExactIncidence E K) : (¬ ∃ x y, K x y) ↔ AtMostOne m E := by
  classical
  constructor
  · intro hn x y hx hy
    by_contra hne
    exact hn ⟨x,y,(hk x y).2 ⟨hx,hy,hne⟩⟩
  · intro hu
    rintro ⟨x,y,h⟩
    have hd := (hk x y).1 h
    exact hd.2.2 (hu x y hd.1 hd.2.1)

theorem active_psr_iff_unique (m : Model) (E : m.D → Prop) (K : m.D → m.D → Prop)
    (hk : ExactIncidence E K) : LevelDemand (factFrom K) (ActiveDemand K) ↔ AtMostOne m E :=
  (active_psr_iff_empty K).trans (empty_incidence_iff_unique m E K hk)

-- The new restricted requirement is compatible with every Phase XII model.
def RestrictedRealization (m : Model) (E : m.D → Prop) : Prop :=
  ∃ (H : Bool → m.D → m.D → Prop) (K : m.D → m.D → Prop),
    UnifiedMetaphysicsPhase5.ExpandedBase m E H ∧ ExactIncidence E K ∧
    FactBase m E (factFrom K) token (WFrom K) ∧ LevelDemand (factFrom K) (TokenDemand K)

theorem restricted_realization_iff (m : Model) (E : m.D → Prop) :
    RestrictedRealization m E ↔ RelationalRealization m E := by
  constructor
  · rintro ⟨H,K,h,hk,hf,_⟩; exact ⟨H,K,h,hk,hf⟩
  · rintro ⟨H,K,h,hk,hf⟩; exact ⟨H,K,h,hk,hf,restricted_psr K⟩

variable {Y : Type} (S : Y → Y → Prop)

theorem restricted_uniqueness_independent (hY : Nonempty Y) (hi : ∀ y, ¬ S y y)
    (ht : ∀ u v w, S u v → S v w → S u w) (hw : WellFounded S) :
    (∃ (m : Model) (E : m.D → Prop), RestrictedRealization m E ∧ ExactDerived m E S ∧ ExactlyOne m E) ∧
    (∃ (m : Model) (E : m.D → Prop), RestrictedRealization m E ∧ ExactDerived m E S ∧ ¬ ExactlyOne m E) := by
  obtain ⟨⟨m,E,h,he,hu⟩,⟨n,F,h',he',hu'⟩⟩ :=
    UnifiedMetaphysicsPhase12.relational_uniqueness_independent S hY hi ht hw
  exact ⟨⟨m,E,(restricted_realization_iff m E).2 h,he,hu⟩,
    ⟨n,F,(restricted_realization_iff n F).2 h',he',hu'⟩⟩

-- Arbitrarily many further designated explanations, with a final exemption.
-- These layers replace the canonical two-level fact graph, and do not
-- assert its uniqueTerminal / exactEdge requirements for the new token.
abbrev LayerFact (X : Type) := Nat × (X × X)
def layerRel {X : Type} (K : X → X → Prop) (p q : LayerFact X) : Prop :=
  p.2 = q.2 ∧ K q.2.1 q.2.2 ∧ p.1 < q.1
abbrev layerModel {X : Type} (K : X → X → Prop) : Model where
  D := LayerFact X
  R := layerRel K
  sphere := fun _ => True
  marker := fun d => K d.2.1 d.2.2 ∧ 0 < d.1

def layerPoint {X : Type} (n : Nat) (x y : X) : LayerFact X := (n,(x,y))
def PositiveDemand {X : Type} (K : X → X → Prop) (d : LayerFact X) : Prop :=
  K d.2.1 d.2.2 ∧ 0 < d.1

theorem layer_irrefl {X : Type} (K : X → X → Prop) (p : LayerFact X) : ¬ layerRel K p p :=
  fun h => Nat.lt_irrefl _ h.2.2

theorem layer_trans {X : Type} (K : X → X → Prop) (p q r : LayerFact X)
    (hp : layerRel K p q) (hq : layerRel K q r) : layerRel K p r :=
  ⟨hp.1.trans hq.1,hq.2.1,Nat.lt_trans hp.2.2 hq.2.2⟩

theorem layer_wellFounded {X : Type} (K : X → X → Prop) : WellFounded (layerModel K).R := by
  refine ⟨?_⟩
  intro p
  refine (measure (fun d : LayerFact X => d.1)).wf.induction (C := fun d => Acc (layerModel K).R d) p ?_
  intro q ih
  refine Acc.intro q ?_
  intro r hr
  exact ih r hr.2.2

theorem layer_no_regress {X : Type} (K : X → X → Prop) : ¬ Extension.HasRegress (layerModel K) := by
  rintro ⟨f,hf⟩
  have h : ∀ n : Nat, (f n).1 + n ≤ (f 0).1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : (f (n+1)).1 < (f n).1 := (hf n).2.2
      omega
  have hb := h ((f 0).1 + 1)
  omega

theorem layer_derived_iff {X : Type} (K : X → X → Prop) (d : LayerFact X) :
    Derived (layerModel K) d ↔ PositiveDemand K d := by
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨hg.2.1,Nat.zero_lt_of_lt hg.2.2⟩
  · rintro ⟨hk,hn⟩
    exact ⟨(0,d.2),rfl,hk,hn⟩

theorem layer_psr {X : Type} (K : X → X → Prop) : LevelDemand (layerModel K) (PositiveDemand K) :=
  fun d hd => (layer_derived_iff K d).2 hd

theorem layer_zero_terminal {X : Type} (K : X → X → Prop) (x y : X) :
    ¬ Derived (layerModel K) (layerPoint 0 x y) := by
  intro h
  exact Nat.lt_irrefl 0 ((layer_derived_iff K _).1 h).2

theorem layer_step {X : Type} (K : X → X → Prop) (x y : X) (hk : K x y) (n : Nat) :
    (layerModel K).R (layerPoint n x y) (layerPoint (n+1) x y) :=
  ⟨rfl,hk,Nat.lt_succ_self n⟩

theorem layer_designated_reason_derived {X : Type} (K : X → X → Prop) (x y : X) (hk : K x y) :
    ∃ g d, (layerModel K).R g d ∧ Derived (layerModel K) g ∧ ¬ Derived (layerModel K) (layerPoint 0 x y) :=
  ⟨layerPoint 1 x y,layerPoint 2 x y,layer_step K x y hk 1,
    ⟨layerPoint 0 x y,layer_step K x y hk 0⟩,layer_zero_terminal K x y⟩

theorem layer_every_finite_chain {X : Type} (K : X → X → Prop) (x y : X) (hk : K x y) (n : Nat) :
    UnifiedMetaphysicsPhase5.Chain (layerModel K) n :=
  ⟨fun i => layerPoint i x y,fun i _ => layer_step K x y hk i⟩

theorem layer_local_bound {X : Type} (K : X → X → Prop) (d : LayerFact X) (n : Nat)
    (h : UnifiedMetaphysicsPhase6.DescendingFrom (layerModel K) d n) : n ≤ d.1 := by
  obtain ⟨f,h0,hf⟩ := h
  have hb : ∀ i, i ≤ n → (f i).1 + i ≤ d.1 := by
    intro i
    induction i with
    | zero => intro _; simp [h0]
    | succ i ih =>
      intro hi
      have hp := ih (by omega)
      have hs : (f (i+1)).1 < (f i).1 := (hf i (by omega)).2.2
      omega
  have hd := hb n (Nat.le_refl n)
  omega

theorem layer_exact_descent {X : Type} (K : X → X → Prop) (x y : X) (hk : K x y) (n : Nat) :
    UnifiedMetaphysicsPhase6.DescendingFrom (layerModel K) (layerPoint n x y) n ∧
    ∀ d, UnifiedMetaphysicsPhase6.DescendingFrom (layerModel K) (layerPoint n x y) d → d ≤ n := by
  constructor
  · refine ⟨fun i => layerPoint (n-i) x y,by simp,?_⟩
    intro i hi
    change (x,y) = (x,y) ∧ K x y ∧ n-(i+1) < n-i
    exact ⟨rfl,hk,by omega⟩
  · intro d hd
    exact layer_local_bound K _ d hd

theorem finite_escalation_consistent {X : Type} (K : X → X → Prop) (x y : X) (hk : K x y) (n : Nat) :
    WellFounded (layerModel K).R ∧ ¬ Extension.HasRegress (layerModel K) ∧
    LevelDemand (layerModel K) (PositiveDemand K) ∧
    UnifiedMetaphysicsPhase6.DescendingFrom (layerModel K) (layerPoint n x y) n ∧
    ¬ Derived (layerModel K) (layerPoint 0 x y) :=
  ⟨layer_wellFounded K,layer_no_regress K,layer_psr K,(layer_exact_descent K x y hk n).1,
    layer_zero_terminal K x y⟩


-- Preserve the exact arbitrary-cardinality result under restricted PSR.
theorem exact_realizability_restricted_iff (X : Type) (hX : Nonempty X) (hY : Nonempty Y) :
    (∃ (m : Model) (E : m.D → Prop), RestrictedRealization m E ∧ ExactDerived m E S ∧
      Nonempty (X ≃ {x : m.D // E x})) ↔
    ((∀ y, ¬ S y y) ∧ (∀ u v w, S u v → S v w → S u w) ∧ WellFounded S) := by
  constructor
  · rintro ⟨m,E,h,he,hc⟩
    exact (UnifiedMetaphysicsPhase12.exact_realizability_relational_iff S X hX hY).1
      ⟨m,E,(restricted_realization_iff m E).1 h,he,hc⟩
  · intro h
    obtain ⟨m,E,hr,he,hc⟩ := (UnifiedMetaphysicsPhase12.exact_realizability_relational_iff S X hX hY).2 h
    exact ⟨m,E,(restricted_realization_iff m E).2 hr,he,hc⟩

-- A concrete plural object-model alongside the alternative layered fact
-- model for its explicit incidence table. No claim of FactBase for the
-- layered graph itself is made here.
theorem twin_with_finite_escalation (b : Y) (hi : ∀ y, ¬ S y y)
    (ht : ∀ u v w, S u v → S v w → S u w) (hw : WellFounded S) (n : Nat) :
    RestrictedRealization (deep Bool S) (@esse Bool Y) ∧
    ¬ ExactlyOne (deep Bool S) (@esse Bool Y) ∧
    WellFounded (layerModel (@UnifiedMetaphysicsPhase12.twinTable Y)).R ∧
    ¬ Extension.HasRegress (layerModel (@UnifiedMetaphysicsPhase12.twinTable Y)) ∧
    LevelDemand (layerModel (@UnifiedMetaphysicsPhase12.twinTable Y))
      (PositiveDemand (@UnifiedMetaphysicsPhase12.twinTable Y)) ∧
    UnifiedMetaphysicsPhase6.DescendingFrom (layerModel (@UnifiedMetaphysicsPhase12.twinTable Y))
      (layerPoint n (Sum.inl false : Domain Bool Y) (Sum.inl true)) n := by
  have h := finite_escalation_consistent (@UnifiedMetaphysicsPhase12.twinTable Y)
    (Sum.inl false) (Sum.inl true) True.intro n
  exact ⟨(restricted_realization_iff _ _).2 (UnifiedMetaphysicsPhase12.twin_relational S b hi ht hw),
    UnifiedMetaphysicsPhase10.twin_not_unique S,h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

end OIT.UnifiedMetaphysicsPhase13

#print axioms OIT.UnifiedMetaphysicsPhase13.hereditary_closed
#print axioms OIT.UnifiedMetaphysicsPhase13.closed_iff_empty
#print axioms OIT.UnifiedMetaphysicsPhase13.hereditary_psr_iff_empty
#print axioms OIT.UnifiedMetaphysicsPhase13.psr_requires_exemption
#print axioms OIT.UnifiedMetaphysicsPhase13.hereditary_distinction_psr_unique
#print axioms OIT.UnifiedMetaphysicsPhase13.reason_psr_iff_unique
#print axioms OIT.UnifiedMetaphysicsPhase13.restricted_psr
#print axioms OIT.UnifiedMetaphysicsPhase13.primitive_underived
#print axioms OIT.UnifiedMetaphysicsPhase13.primitive_not_token
#print axioms OIT.UnifiedMetaphysicsPhase13.incidence_exempt_reason
#print axioms OIT.UnifiedMetaphysicsPhase13.active_hereditary
#print axioms OIT.UnifiedMetaphysicsPhase13.primitive_psr_iff_empty
#print axioms OIT.UnifiedMetaphysicsPhase13.active_psr_iff_empty
#print axioms OIT.UnifiedMetaphysicsPhase13.empty_incidence_iff_unique
#print axioms OIT.UnifiedMetaphysicsPhase13.active_psr_iff_unique
#print axioms OIT.UnifiedMetaphysicsPhase13.restricted_realization_iff
#print axioms OIT.UnifiedMetaphysicsPhase13.restricted_uniqueness_independent
#print axioms OIT.UnifiedMetaphysicsPhase13.layer_irrefl
#print axioms OIT.UnifiedMetaphysicsPhase13.layer_trans
#print axioms OIT.UnifiedMetaphysicsPhase13.layer_wellFounded
#print axioms OIT.UnifiedMetaphysicsPhase13.layer_no_regress
#print axioms OIT.UnifiedMetaphysicsPhase13.layer_derived_iff
#print axioms OIT.UnifiedMetaphysicsPhase13.layer_psr
#print axioms OIT.UnifiedMetaphysicsPhase13.layer_zero_terminal
#print axioms OIT.UnifiedMetaphysicsPhase13.layer_step
#print axioms OIT.UnifiedMetaphysicsPhase13.layer_designated_reason_derived
#print axioms OIT.UnifiedMetaphysicsPhase13.layer_every_finite_chain
#print axioms OIT.UnifiedMetaphysicsPhase13.layer_local_bound
#print axioms OIT.UnifiedMetaphysicsPhase13.layer_exact_descent
#print axioms OIT.UnifiedMetaphysicsPhase13.finite_escalation_consistent
#print axioms OIT.UnifiedMetaphysicsPhase13.exact_realizability_restricted_iff
#print axioms OIT.UnifiedMetaphysicsPhase13.twin_with_finite_escalation
#eval Lean.versionString

/- Phase XIV: semantic audit of explanatory independence and identity-free
   structural evidence. All syntax is first order; quantification over
   interpretations and formula codes is metatheoretic. Equality-free is an
   explicit restriction on proposed evidence, not on the ambient logic.
   Pullback invariance is stronger than automorphism invariance. Neither
   an acyclic incidence graph nor a syntactically primitive predicate alone
   proves metaphysical explanatory priority. -/
namespace OIT.UnifiedMetaphysicsPhase14
open OIT
open OIT.DyadicV4 (push push_map)
open OIT.StructuralIndiscernibilityAudit (SFormula SEval)
open OIT.GroundingAdequacyAudit (GroundSound GroundTotal ProfileInvariant RestrictedInjective)
open OIT.ThomisticAudit (ExactlyOne)
open OIT.UnifiedMetaphysicsPhase10 (Domain deep esse edge)
open OIT.UnifiedMetaphysicsPhase11 (Diff)
open OIT.UnifiedMetaphysicsPhase12 (ExactIncidence factFrom RelationalRealization)

-- A semantic diagnostic relative to a specified background, not a definition
-- of the metaphysical notion of explanation.
def Consequence {M : Type} (B P : M → Prop) : Prop := ∀ m, B m → P m
def SoundBridge {M : Type} (B A T : M → Prop) : Prop := ∀ m, B m → A m → T m
def CompleteBridge {M : Type} (B A T : M → Prop) : Prop := ∀ m, B m → T m → A m
def Varies {M : Type} (B T : M → Prop) : Prop :=
  (∃ m, B m ∧ T m) ∧ (∃ m, B m ∧ ¬ T m)
def FixedEvidenceCounterexample {M : Type} (B A T : M → Prop) : Prop :=
  ∃ m, B m ∧ A m ∧ ¬ T m

theorem sound_excludes_counterexample {M : Type} (B A T : M → Prop)
    (h : SoundBridge B A T) : ¬ FixedEvidenceCounterexample B A T := by
  rintro ⟨m,hb,ha,hn⟩
  exact hn (h m hb ha)

theorem no_counterexample_sound {M : Type} (B A T : M → Prop)
    (h : ¬ FixedEvidenceCounterexample B A T) : SoundBridge B A T := by
  classical
  intro m hb ha
  by_contra hn
  exact h ⟨m,hb,ha,hn⟩

theorem sound_iff_no_counterexample {M : Type} (B A T : M → Prop) :
    SoundBridge B A T ↔ ¬ FixedEvidenceCounterexample B A T :=
  ⟨sound_excludes_counterexample B A T,no_counterexample_sound B A T⟩

theorem sound_complete_equivalence {M : Type} (B A T : M → Prop)
    (hs : SoundBridge B A T) (hc : CompleteBridge B A T) :
    ∀ m, B m → (A m ↔ T m) :=
  fun m hb => ⟨hs m hb,hc m hb⟩

theorem sound_complete_transfer_variation {M : Type} (B A T : M → Prop)
    (hs : SoundBridge B A T) (hc : CompleteBridge B A T) (hv : Varies B T) : Varies B A := by
  obtain ⟨⟨m,hb,ht⟩,⟨n,hn,htn⟩⟩ := hv
  exact ⟨⟨m,hb,hc m hb ht⟩,⟨n,hn,fun ha => htn (hs n hn ha)⟩⟩

theorem independent_evidence_not_sound {M : Type} (B A T : M → Prop)
    (h : Varies (fun m => B m ∧ A m) T) : ¬ SoundBridge B A T := by
  rintro hs
  obtain ⟨m,⟨hb,ha⟩,hn⟩ := h.2
  exact hn (hs m hb ha)

theorem background_not_entails_target {M : Type} (B A T : M → Prop)
    (h : Varies (fun m => B m ∧ A m) T) : ¬ Consequence B T := by
  rintro ht
  obtain ⟨m,⟨hb,_⟩,hn⟩ := h.2
  exact hn (ht m hb)

-- Evidence and target can be specified independently, with a substantive
-- bridge subsequently imposed. Mutual entailment under that bridge does
-- not imply that the bridge follows from the initial background.
abbrev Cases := Bool × Bool
def background (_ : Cases) : Prop := True
def observation (m : Cases) : Prop := m.1 = true
def target (m : Cases) : Prop := m.2 = true
def bridge (m : Cases) : Prop := observation m ↔ target m

theorem fixed_observation_variation : Varies (fun m => background m ∧ observation m) target := by
  exact ⟨⟨(true,true),⟨True.intro,rfl⟩,rfl⟩,
    ⟨(true,false),⟨True.intro,rfl⟩,by intro h; cases h⟩⟩

theorem observation_not_sound : ¬ SoundBridge background observation target :=
  independent_evidence_not_sound background observation target fixed_observation_variation

theorem bridge_not_background_consequence : ¬ Consequence background bridge := by
  intro h
  have hbad : target (true,false) := (h (true,false) True.intro).1 rfl
  exact (show ¬ target (true,false) by intro h; cases h) hbad

theorem bridge_preserves_target_variation : Varies bridge target := by
  exact ⟨⟨(true,true),Iff.rfl,rfl⟩,⟨(false,false),Iff.rfl,by intro h; cases h⟩⟩

theorem bridge_sound_complete : SoundBridge bridge observation target ∧
    CompleteBridge bridge observation target :=
  ⟨fun _ h => h.1,fun _ h => h.2⟩

theorem bridge_plus_evidence_entails : Consequence (fun m => bridge m ∧ observation m) target :=
  fun _ h => h.1.1 h.2

-- Genuine FOL fragment: no occurrences of the logical identity symbol.
def EqFree {U B : Type} : SFormula U B → Prop
  | .unary _ _ => True
  | .binary _ _ _ => True
  | .equal _ _ => False
  | .bot => True
  | .imp f g => EqFree f ∧ EqFree g
  | .all f => EqFree f

-- Surjective strong relational homomorphisms preserve and reflect every
-- equality-free formula, including negation and universal quantification.
theorem equality_free_transfer {X Y U B : Type}
    (I : U → X → Prop) (J : B → X → X → Prop)
    (I' : U → Y → Prop) (J' : B → Y → Y → Prop) (q : X → Y)
    (hs : Function.Surjective q)
    (hu : ∀ u x, I u x ↔ I' u (q x))
    (hb : ∀ b x y, J b x y ↔ J' b (q x) (q y)) :
    ∀ (f : SFormula U B), EqFree f → ∀ ρ,
      SEval I J ρ f ↔ SEval I' J' (fun n => q (ρ n)) f := by
  intro f
  induction f with
  | unary u i => intro _ ρ; exact hu u (ρ i)
  | binary b i j => intro _ ρ; exact hb b (ρ i) (ρ j)
  | equal i j => intro h _; exact h.elim
  | bot => intro _ ρ; rfl
  | imp f g ihf ihg =>
    intro h ρ
    change (SEval I J ρ f → SEval I J ρ g) ↔
      (SEval I' J' (fun n => q (ρ n)) f → SEval I' J' (fun n => q (ρ n)) g)
    exact ⟨fun h₁ hf => (ihg h.2 ρ).mp (h₁ ((ihf h.1 ρ).mpr hf)),
      fun h₁ hf => (ihg h.2 ρ).mpr (h₁ ((ihf h.1 ρ).mp hf))⟩
  | all f ih =>
    intro h ρ
    change (∀ x, SEval I J (push x ρ) f) ↔
      (∀ y, SEval I' J' (push y (fun n => q (ρ n))) f)
    constructor
    · intro ha y
      obtain ⟨x,rfl⟩ := hs y
      rw [← push_map q x ρ]
      exact (ih h (push x ρ)).mp (ha x)
    · intro ha x
      apply (ih h (push x ρ)).mpr
      rw [push_map q x ρ]
      exact ha (q x)

def pairEnv {X : Type} (x y : X) : Nat → X := push x (fun _ => y)

theorem pairEnv_map {X Y : Type} (q : X → Y) (x y : X) :
    (fun n => q (pairEnv x y n)) = pairEnv (q x) (q y) := by
  funext n
  cases n <;> rfl

theorem equality_free_pair_transfer {X Y U B : Type}
    (I : U → X → Prop) (J : B → X → X → Prop)
    (I' : U → Y → Prop) (J' : B → Y → Y → Prop) (q : X → Y)
    (hs : Function.Surjective q) (hu : ∀ u x, I u x ↔ I' u (q x))
    (hb : ∀ b x y, J b x y ↔ J' b (q x) (q y))
    (f : SFormula U B) (hf : EqFree f) (x y : X) :
    SEval I J (pairEnv x y) f ↔ SEval I' J' (pairEnv (q x) (q y)) f := by
  have h := equality_free_transfer I J I' J' q hs hu hb f hf (pairEnv x y)
  rw [pairEnv_map q x y] at h
  exact h

theorem equality_free_pair_invariant {X Y U B : Type}
    (I : U → X → Prop) (J : B → X → X → Prop)
    (I' : U → Y → Prop) (J' : B → Y → Y → Prop) (q : X → Y)
    (hs : Function.Surjective q) (hu : ∀ u x, I u x ↔ I' u (q x))
    (hb : ∀ b x y, J b x y ↔ J' b (q x) (q y))
    (f : SFormula U B) (hf : EqFree f) (x x' y y' : X)
    (hx : q x = q x') (hy : q y = q y') :
    SEval I J (pairEnv x y) f ↔ SEval I J (pairEnv x' y') f := by
  have h₁ := equality_free_pair_transfer I J I' J' q hs hu hb f hf x y
  have h₂ := equality_free_pair_transfer I J I' J' q hs hu hb f hf x' y'
  rw [hx,hy] at h₁
  exact h₁.trans h₂.symm

-- A family of proposed evidence formulas must be supplied in the reduct.
-- No new predicate may secretly be interpreted as the target relation.
def FormulaWitness {X U B F : Type} (I : U → X → Prop) (J : B → X → X → Prop)
    (forms : F → SFormula U B) (g : F) (x y : X) : Prop :=
  SEval I J (pairEnv x y) (forms g)

theorem equality_free_witness_invariant {X Y U B F : Type}
    (I : U → X → Prop) (J : B → X → X → Prop)
    (I' : U → Y → Prop) (J' : B → Y → Y → Prop) (q : X → Y)
    (hs : Function.Surjective q) (hu : ∀ u x, I u x ↔ I' u (q x))
    (hb : ∀ b x y, J b x y ↔ J' b (q x) (q y))
    (forms : F → SFormula U B) (hf : ∀ g, EqFree (forms g)) :
    ProfileInvariant q (FormulaWitness I J forms) := by
  intro g x x' y y' hx hy
  exact equality_free_pair_invariant I J I' J' q hs hu hb (forms g) (hf g) x x' y y' hx hy

theorem equality_free_adequacy_requires_injective {X Y U B F : Type}
    (E : X → Prop) (I : U → X → Prop) (J : B → X → X → Prop)
    (I' : U → Y → Prop) (J' : B → Y → Y → Prop) (q : X → Y)
    (hq : Function.Surjective q) (hu : ∀ u x, I u x ↔ I' u (q x))
    (hb : ∀ b x y, J b x y ↔ J' b (q x) (q y))
    (forms : F → SFormula U B) (hf : ∀ g, EqFree (forms g))
    (hs : GroundSound E (FormulaWitness I J forms))
    (ht : GroundTotal E (FormulaWitness I J forms)) : RestrictedInjective E q :=
  GroundingAdequacyAudit.adequate_total_implies_injective E q (FormulaWitness I J forms) hs
    (equality_free_witness_invariant I J I' J' q hq hu hb forms hf) ht

theorem equality_free_no_exact_definition {X Y U B : Type}
    (E : X → Prop) (I : U → X → Prop) (J : B → X → X → Prop)
    (I' : U → Y → Prop) (J' : B → Y → Y → Prop) (q : X → Y)
    (hq : Function.Surjective q) (hu : ∀ u x, I u x ↔ I' u (q x))
    (hb : ∀ b x y, J b x y ↔ J' b (q x) (q y))
    (x y : X) (hx : E x) (hy : E y) (hn : x ≠ y) (he : q x = q y) :
    ¬ ∃ f : SFormula U B, EqFree f ∧ ExactIncidence E (fun u v => SEval I J (pairEnv u v) f) := by
  rintro ⟨f,hf,hd⟩
  have hxy := (hd x y).2 ⟨hx,hy,hn⟩
  have hxx := (equality_free_pair_invariant I J I' J' q hq hu hb f hf x x y x rfl he.symm).1 hxy
  exact ((hd x x).1 hxx).2.2 rfl

-- Exact same derived relation, with any nonempty primitive fiber.
def cloneMap {X Z Y : Type} (q : X → Z) : Domain X Y → Domain Z Y
  | Sum.inl x => Sum.inl (q x)
  | Sum.inr y => Sum.inr y

def obsU (X Y : Type) : Unit → Domain X Y → Prop := fun _ => esse
def obsB (X : Type) {Y : Type} (S : Y → Y → Prop) : Unit → Domain X Y → Domain X Y → Prop :=
  fun _ => edge S

theorem clone_surjective {X Z Y : Type} (q : X → Z) (h : Function.Surjective q) :
    Function.Surjective (@cloneMap X Z Y q) := by
  intro v
  cases v with
  | inl z => obtain ⟨x,rfl⟩ := h z; exact ⟨Sum.inl x,rfl⟩
  | inr y => exact ⟨Sum.inr y,rfl⟩

theorem clone_esse {X Z Y : Type} (q : X → Z) (x : Domain X Y) :
    esse x ↔ esse (cloneMap q x) := by
  cases x <;> rfl

theorem clone_edge {X Z Y : Type} (q : X → Z) (S : Y → Y → Prop) (x y : Domain X Y) :
    edge S x y ↔ edge S (cloneMap q x) (cloneMap q y) := by
  cases x <;> cases y <;> rfl

theorem clone_formula_transfer {X Z Y : Type} (q : X → Z) (hq : Function.Surjective q)
    (S : Y → Y → Prop) (f : SFormula Unit Unit) (hf : EqFree f) (ρ : Nat → Domain X Y) :
    SEval (obsU X Y) (obsB X S) ρ f ↔
      SEval (obsU Z Y) (obsB Z S) (fun n => cloneMap q (ρ n)) f :=
  equality_free_transfer _ _ _ _ (cloneMap q) (clone_surjective q hq)
    (fun _ x => clone_esse q x) (fun _ x y => clone_edge q S x y) f hf ρ

def collapse {Y : Type} : Domain Bool Y → Domain Unit Y := cloneMap (fun _ : Bool => ())

theorem collapse_surjective (Y : Type) : Function.Surjective (@collapse Y) := by
  change Function.Surjective (@cloneMap Bool Unit Y (fun _ : Bool => ()))
  apply clone_surjective
  intro z
  cases z
  exact ⟨false,rfl⟩

theorem twin_no_identity_free_incidence {Y : Type} (S : Y → Y → Prop) :
    ¬ ∃ f : SFormula Unit Unit, EqFree f ∧
      ExactIncidence (@esse Bool Y) (fun x y => SEval (obsU Bool Y) (obsB Bool S) (pairEnv x y) f) := by
  exact equality_free_no_exact_definition (@esse Bool Y) (obsU Bool Y) (obsB Bool S)
    (obsU Unit Y) (obsB Unit S) collapse (collapse_surjective Y)
    (fun _ x => clone_esse (fun _ : Bool => ()) x)
    (fun _ x y => clone_edge (fun _ : Bool => ()) S x y)
    (Sum.inl false) (Sum.inl true) True.intro True.intro (by
      intro h
      have he : false = true := Sum.inl.inj h
      cases he) rfl

-- The ambient language still has identity. This formula works precisely
-- because it fails the stricter equality-free/collapse test.
def neqF : SFormula Unit Unit := .imp (.equal 0 1) .bot

theorem neqF_correct {X U B : Type} (I : U → X → Prop) (J : B → X → X → Prop)
    (x y : X) : SEval I J (pairEnv x y) (.imp (.equal 0 1) .bot) ↔ x ≠ y := Iff.rfl

theorem neqF_not_equality_free : ¬ EqFree neqF := by
  intro h
  exact h.1

theorem twin_identity_detects_collapse {Y : Type} (S : Y → Y → Prop) :
    SEval (obsU Bool Y) (obsB Bool S) (pairEnv (Sum.inl false) (Sum.inl true)) neqF ∧
    ¬ SEval (obsU Unit Y) (obsB Unit S) (pairEnv (Sum.inl ()) (Sum.inl ())) neqF := by
  constructor
  · change (Sum.inl false : Domain Bool Y) ≠ Sum.inl true
    intro h
    have he : false = true := Sum.inl.inj h
    cases he
  · intro h
    exact h rfl

-- An existing full OIT realization admits an explicit incidence table and
-- an acyclic fact graph, but no equality-free exact definition in the
-- specified clone-invariant reduct. This is a limitation of the model as
-- a noncircular explanatory proposal, not an inconsistency of the model.
theorem twin_realization_explanatory_gap {Y : Type} (S : Y → Y → Prop) (b : Y)
    (hi : ∀ y, ¬ S y y) (ht : ∀ u v w, S u v → S v w → S u w) (hw : WellFounded S) :
    RelationalRealization (deep Bool S) (@esse Bool Y) ∧
    ¬ ExactlyOne (deep Bool S) (@esse Bool Y) ∧
    (∃ K : Domain Bool Y → Domain Bool Y → Prop, ExactIncidence (@esse Bool Y) K ∧
      WellFounded (factFrom K).R) ∧
    ¬ ∃ f : SFormula Unit Unit, EqFree f ∧
      ExactIncidence (@esse Bool Y) (fun x y => SEval (obsU Bool Y) (obsB Bool S) (pairEnv x y) f) := by
  exact ⟨UnifiedMetaphysicsPhase12.twin_relational S b hi ht hw,
    UnifiedMetaphysicsPhase10.twin_not_unique S,
    ⟨UnifiedMetaphysicsPhase12.twinTable,UnifiedMetaphysicsPhase12.twin_table_exact Y,
      UnifiedMetaphysicsPhase12.incidence_wellFounded _⟩,twin_no_identity_free_incidence S⟩

-- The reduct cannot distinguish the single and twin realization by
-- equality-free sentences. We state the stronger assignment transfer.
theorem single_twin_reduct_gap {Y : Type} (S : Y → Y → Prop) (b : Y)
    (hi : ∀ y, ¬ S y y) (ht : ∀ u v w, S u v → S v w → S u w) (hw : WellFounded S) :
    RelationalRealization (deep Unit S) (@esse Unit Y) ∧
    RelationalRealization (deep Bool S) (@esse Bool Y) ∧
    ExactlyOne (deep Unit S) (@esse Unit Y) ∧
    ¬ ExactlyOne (deep Bool S) (@esse Bool Y) ∧
    (∀ (f : SFormula Unit Unit), EqFree f → ∀ (ρ : Nat → Domain Bool Y),
      SEval (obsU Bool Y) (obsB Bool S) ρ f ↔
        SEval (obsU Unit Y) (obsB Unit S) (fun n => collapse (ρ n)) f) := by
  exact ⟨UnifiedMetaphysicsPhase12.single_relational S b hi ht hw,
    UnifiedMetaphysicsPhase12.twin_relational S b hi ht hw,
    UnifiedMetaphysicsPhase10.single_unique S,UnifiedMetaphysicsPhase10.twin_not_unique S,
    fun f hf ρ => clone_formula_transfer (fun _ : Bool => ()) (fun z => ⟨false,by cases z; rfl⟩) S f hf ρ⟩

end OIT.UnifiedMetaphysicsPhase14

#print axioms OIT.UnifiedMetaphysicsPhase14.sound_excludes_counterexample
#print axioms OIT.UnifiedMetaphysicsPhase14.no_counterexample_sound
#print axioms OIT.UnifiedMetaphysicsPhase14.sound_iff_no_counterexample
#print axioms OIT.UnifiedMetaphysicsPhase14.sound_complete_equivalence
#print axioms OIT.UnifiedMetaphysicsPhase14.sound_complete_transfer_variation
#print axioms OIT.UnifiedMetaphysicsPhase14.independent_evidence_not_sound
#print axioms OIT.UnifiedMetaphysicsPhase14.background_not_entails_target
#print axioms OIT.UnifiedMetaphysicsPhase14.fixed_observation_variation
#print axioms OIT.UnifiedMetaphysicsPhase14.observation_not_sound
#print axioms OIT.UnifiedMetaphysicsPhase14.bridge_not_background_consequence
#print axioms OIT.UnifiedMetaphysicsPhase14.bridge_preserves_target_variation
#print axioms OIT.UnifiedMetaphysicsPhase14.bridge_sound_complete
#print axioms OIT.UnifiedMetaphysicsPhase14.bridge_plus_evidence_entails
#print axioms OIT.UnifiedMetaphysicsPhase14.equality_free_transfer
#print axioms OIT.UnifiedMetaphysicsPhase14.pairEnv_map
#print axioms OIT.UnifiedMetaphysicsPhase14.equality_free_pair_transfer
#print axioms OIT.UnifiedMetaphysicsPhase14.equality_free_pair_invariant
#print axioms OIT.UnifiedMetaphysicsPhase14.equality_free_witness_invariant
#print axioms OIT.UnifiedMetaphysicsPhase14.equality_free_adequacy_requires_injective
#print axioms OIT.UnifiedMetaphysicsPhase14.equality_free_no_exact_definition
#print axioms OIT.UnifiedMetaphysicsPhase14.clone_surjective
#print axioms OIT.UnifiedMetaphysicsPhase14.clone_esse
#print axioms OIT.UnifiedMetaphysicsPhase14.clone_edge
#print axioms OIT.UnifiedMetaphysicsPhase14.clone_formula_transfer
#print axioms OIT.UnifiedMetaphysicsPhase14.collapse_surjective
#print axioms OIT.UnifiedMetaphysicsPhase14.twin_no_identity_free_incidence
#print axioms OIT.UnifiedMetaphysicsPhase14.neqF_correct
#print axioms OIT.UnifiedMetaphysicsPhase14.neqF_not_equality_free
#print axioms OIT.UnifiedMetaphysicsPhase14.twin_identity_detects_collapse
#print axioms OIT.UnifiedMetaphysicsPhase14.twin_realization_explanatory_gap
#print axioms OIT.UnifiedMetaphysicsPhase14.single_twin_reduct_gap
#eval Lean.versionString

/- Phase XV: canonical qualitative quotient and the exact anti-cloning
   criterion. The observational signature is unary/binary and equality-free
   transfer uses Phase XIV. Quantification over signatures/maps is meta-level.
   A relational separator can use a parameter; it is not automatically an
   intrinsic or independently justified metaphysical difference. -/
namespace OIT.UnifiedMetaphysicsPhase15
open OIT
open OIT.StructuralIndiscernibilityAudit (SFormula SEval Scoped unary_orbit_indiscernible)
open OIT.GroundingAdequacyAudit (RestrictedInjective)
open OIT.UnifiedMetaphysicsPhase14 (EqFree equality_free_transfer cloneMap clone_surjective clone_esse clone_edge obsU obsB)
open OIT.UnifiedMetaphysicsPhase10 (Domain deep esse edge)
open OIT.UnifiedMetaphysicsPhase12 (RelationalRealization)
open OIT.ThomisticAudit (ExactlyOne)

-- Exact agreement of all unary predicates and all rows and columns.
def Same {X U B : Type} (I : U → X → Prop) (J : B → X → X → Prop) (x y : X) : Prop :=
  (∀ u, I u x ↔ I u y) ∧
  (∀ b z, J b x z ↔ J b y z) ∧
  (∀ b z, J b z x ↔ J b z y)

theorem same_refl {X U B : Type} (I : U → X → Prop) (J : B → X → X → Prop) (x : X) : Same I J x x :=
  ⟨fun _ => Iff.rfl,fun _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

theorem same_symm {X U B : Type} {I : U → X → Prop} {J : B → X → X → Prop} {x y : X}
    (h : Same I J x y) : Same I J y x :=
  ⟨fun u => (h.1 u).symm,fun b z => (h.2.1 b z).symm,fun b z => (h.2.2 b z).symm⟩

theorem same_trans {X U B : Type} {I : U → X → Prop} {J : B → X → X → Prop} {x y z : X}
    (h : Same I J x y) (k : Same I J y z) : Same I J x z :=
  ⟨fun u => (h.1 u).trans (k.1 u),fun b w => (h.2.1 b w).trans (k.2.1 b w),
    fun b w => (h.2.2 b w).trans (k.2.2 b w)⟩

theorem same_binary_congruence {X U B : Type} {I : U → X → Prop} {J : B → X → X → Prop}
    {x x' y y' : X} (hx : Same I J x x') (hy : Same I J y y') (b : B) :
    J b x y ↔ J b x' y' := (hx.2.1 b y).trans (hy.2.2 b x')

structure StrongMap {X Y U B : Type} (I : U → X → Prop) (J : B → X → X → Prop)
    (I' : U → Y → Prop) (J' : B → Y → Y → Prop) (q : X → Y) : Prop where
  onto : Function.Surjective q
  unary : ∀ u x, I u x ↔ I' u (q x)
  binary : ∀ b x y, J b x y ↔ J' b (q x) (q y)

theorem strong_kernel_same {X Y U B : Type} {I : U → X → Prop} {J : B → X → X → Prop}
    {I' : U → Y → Prop} {J' : B → Y → Y → Prop} {q : X → Y}
    (h : StrongMap I J I' J' q) {x y : X} (he : q x = q y) : Same I J x y := by
  refine ⟨?_,?_,?_⟩
  · intro u
    rw [h.unary u x,h.unary u y,he]
  · intro b z
    rw [h.binary b x z,h.binary b y z,he]
  · intro b z
    rw [h.binary b z x,h.binary b z y,he]

-- The canonical quotient collapses exactly, not merely some, duplicates.
def twinSetoid {X U B : Type} (I : U → X → Prop) (J : B → X → X → Prop) : Setoid X where
  r := Same I J
  iseqv := ⟨same_refl I J,fun h => same_symm h,fun h k => same_trans h k⟩

abbrev Reduced {X U B : Type} (I : U → X → Prop) (J : B → X → X → Prop) :=
  Quotient (twinSetoid I J)

def classOf {X U B : Type} (I : U → X → Prop) (J : B → X → X → Prop) (x : X) : Reduced I J :=
  Quotient.mk (twinSetoid I J) x

theorem class_eq_iff {X U B : Type} (I : U → X → Prop) (J : B → X → X → Prop) (x y : X) :
    classOf I J x = classOf I J y ↔ Same I J x y := by
  constructor
  · intro h
    change Quotient.mk (twinSetoid I J) x = Quotient.mk (twinSetoid I J) y at h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

theorem class_surjective {X U B : Type} (I : U → X → Prop) (J : B → X → X → Prop) :
    Function.Surjective (classOf I J) := by
  intro c
  refine Quotient.inductionOn c ?_
  intro x
  exact ⟨x,rfl⟩

def reducedU {X U B : Type} (I : U → X → Prop) (J : B → X → X → Prop) (u : U) (c : Reduced I J) : Prop :=
  ∃ x, classOf I J x = c ∧ I u x

def reducedB {X U B : Type} (I : U → X → Prop) (J : B → X → X → Prop) (b : B) (c d : Reduced I J) : Prop :=
  ∃ x y, classOf I J x = c ∧ classOf I J y = d ∧ J b x y

theorem reduced_unary {X U B : Type} (I : U → X → Prop) (J : B → X → X → Prop) (u : U) (x : X) :
    I u x ↔ reducedU I J u (classOf I J x) := by
  constructor
  · intro h
    exact ⟨x,rfl,h⟩
  · rintro ⟨y,he,hy⟩
    exact (((class_eq_iff I J y x).mp he).1 u).mp hy

theorem reduced_binary {X U B : Type} (I : U → X → Prop) (J : B → X → X → Prop) (b : B) (x y : X) :
    J b x y ↔ reducedB I J b (classOf I J x) (classOf I J y) := by
  constructor
  · intro h
    exact ⟨x,y,rfl,rfl,h⟩
  · rintro ⟨u,v,hu,hv,h⟩
    exact (same_binary_congruence ((class_eq_iff I J u x).mp hu) ((class_eq_iff I J v y).mp hv) b).mp h

theorem canonical_strong {X U B : Type} (I : U → X → Prop) (J : B → X → X → Prop) :
    StrongMap I J (reducedU I J) (reducedB I J) (classOf I J) :=
  ⟨class_surjective I J,reduced_unary I J,reduced_binary I J⟩

theorem canonical_formula_transfer {X U B : Type} (I : U → X → Prop) (J : B → X → X → Prop)
    (f : SFormula U B) (hf : EqFree f) (ρ : Nat → X) :
    SEval I J ρ f ↔ SEval (reducedU I J) (reducedB I J) (fun n => classOf I J (ρ n)) f :=
  equality_free_transfer _ _ _ _ (classOf I J) (class_surjective I J)
    (reduced_unary I J) (reduced_binary I J) f hf ρ

theorem quotient_no_duplicates {X U B : Type} (I : U → X → Prop) (J : B → X → X → Prop)
    (c d : Reduced I J) (h : Same (reducedU I J) (reducedB I J) c d) : c = d := by
  obtain ⟨x,rfl⟩ := class_surjective I J c
  obtain ⟨y,rfl⟩ := class_surjective I J d
  apply (class_eq_iff I J x y).2
  refine ⟨?_,?_,?_⟩
  · intro u
    exact (reduced_unary I J u x).trans ((h.1 u).trans (reduced_unary I J u y).symm)
  · intro b z
    exact (reduced_binary I J b x z).trans ((h.2.1 b (classOf I J z)).trans (reduced_binary I J b y z).symm)
  · intro b z
    exact (reduced_binary I J b z x).trans ((h.2.2 b (classOf I J z)).trans (reduced_binary I J b z y).symm)

-- Any strong surjection factors the canonical quotient through its target.
noncomputable def factor {X Y U B : Type} (I : U → X → Prop) (J : B → X → X → Prop)
    (q : X → Y) (hq : Function.Surjective q) (y : Y) : Reduced I J :=
  classOf I J (Classical.choose (hq y))

theorem factor_commutes {X Y U B : Type} {I : U → X → Prop} {J : B → X → X → Prop}
    {I' : U → Y → Prop} {J' : B → Y → Y → Prop} {q : X → Y}
    (h : StrongMap I J I' J' q) (x : X) : factor I J q h.onto (q x) = classOf I J x := by
  apply (class_eq_iff I J _ _).2
  exact strong_kernel_same h (Classical.choose_spec (h.onto (q x)))

theorem factor_surjective {X Y U B : Type} {I : U → X → Prop} {J : B → X → X → Prop}
    {I' : U → Y → Prop} {J' : B → Y → Y → Prop} {q : X → Y}
    (h : StrongMap I J I' J' q) : Function.Surjective (factor I J q h.onto) := by
  intro c
  obtain ⟨x,rfl⟩ := class_surjective I J c
  exact ⟨q x,factor_commutes h x⟩

theorem factor_strong {X Y U B : Type} {I : U → X → Prop} {J : B → X → X → Prop}
    {I' : U → Y → Prop} {J' : B → Y → Y → Prop} {q : X → Y}
    (h : StrongMap I J I' J' q) : StrongMap I' J' (reducedU I J) (reducedB I J) (factor I J q h.onto) := by
  refine ⟨factor_surjective h,?_,?_⟩
  · intro u y
    obtain ⟨x,rfl⟩ := h.onto y
    rw [factor_commutes h x]
    exact (h.unary u x).symm.trans (reduced_unary I J u x)
  · intro b y z
    obtain ⟨x,rfl⟩ := h.onto y
    obtain ⟨w,rfl⟩ := h.onto z
    rw [factor_commutes h x,factor_commutes h w]
    exact (h.binary b x w).symm.trans (reduced_binary I J b x w)

-- Anti-cloning is relative to the named observational signature.
def AntiClone {X U B : Type} (E : X → Prop) (I : U → X → Prop) (J : B → X → X → Prop) : Prop :=
  ∀ x y, E x → E y → Same I J x y → x = y

def AllStrongInjective {X U B : Type} (E : X → Prop) (I : U → X → Prop) (J : B → X → X → Prop) : Prop :=
  ∀ (Y : Type) (I' : U → Y → Prop) (J' : B → Y → Y → Prop) (q : X → Y),
    StrongMap I J I' J' q → RestrictedInjective E q

def RootUniform {X U B : Type} (E : X → Prop) (I : U → X → Prop) (J : B → X → X → Prop) : Prop :=
  ∀ x y, E x → E y → Same I J x y

def Unique {X : Type} (E : X → Prop) : Prop := ∀ x y, E x → E y → x = y

theorem antiClone_iff_quotient_injective {X U B : Type} (E : X → Prop) (I : U → X → Prop) (J : B → X → X → Prop) :
    AntiClone E I J ↔ RestrictedInjective E (classOf I J) := by
  exact ⟨fun h x y hx hy he => h x y hx hy ((class_eq_iff I J x y).1 he),
    fun h x y hx hy he => h x y hx hy ((class_eq_iff I J x y).2 he)⟩

theorem antiClone_iff_all_strong_injective {X U B : Type} (E : X → Prop) (I : U → X → Prop) (J : B → X → X → Prop) :
    AntiClone E I J ↔ AllStrongInjective E I J := by
  constructor
  · intro h Y I' J' q hq x y hx hy he
    exact h x y hx hy (strong_kernel_same hq he)
  · intro h
    exact (antiClone_iff_quotient_injective E I J).2 (h _ _ _ _ (canonical_strong I J))

def Separation {X U B : Type} (E : X → Prop) (I : U → X → Prop) (J : B → X → X → Prop) : Prop :=
  ∀ x y, E x → E y → x ≠ y →
    (∃ u, ¬ (I u x ↔ I u y)) ∨ (∃ b z, ¬ (J b x z ↔ J b y z)) ∨ (∃ b z, ¬ (J b z x ↔ J b z y))

theorem antiClone_iff_separation {X U B : Type} (E : X → Prop) (I : U → X → Prop) (J : B → X → X → Prop) :
    AntiClone E I J ↔ Separation E I J := by
  classical
  constructor
  · intro h x y hx hy hn
    by_contra hbad
    have hs : Same I J x y := by
      refine ⟨?_,?_,?_⟩
      · intro u
        by_contra hu
        exact hbad (Or.inl ⟨u,hu⟩)
      · intro b z
        by_contra hb
        exact hbad (Or.inr (Or.inl ⟨b,z,hb⟩))
      · intro b z
        by_contra hb
        exact hbad (Or.inr (Or.inr ⟨b,z,hb⟩))
    exact hn (h x y hx hy hs)
  · intro h x y hx hy hs
    by_contra hn
    rcases h x y hx hy hn with ⟨u,hu⟩ | ⟨b,z,hb⟩ | ⟨b,z,hb⟩
    · exact hu (hs.1 u)
    · exact hb (hs.2.1 b z)
    · exact hb (hs.2.2 b z)

theorem unique_implies_antiClone {X U B : Type} (E : X → Prop) (I : U → X → Prop) (J : B → X → X → Prop)
    (h : Unique E) : AntiClone E I J := fun x y hx hy _ => h x y hx hy

theorem uniform_antiClone_iff_unique {X U B : Type} (E : X → Prop) (I : U → X → Prop) (J : B → X → X → Prop)
    (h : RootUniform E I J) : AntiClone E I J ↔ Unique E :=
  ⟨fun ha x y hx hy => ha x y hx hy (h x y hx hy),unique_implies_antiClone E I J⟩

theorem uniform_separation_iff_unique {X U B : Type} (E : X → Prop) (I : U → X → Prop) (J : B → X → X → Prop)
    (h : RootUniform E I J) : Separation E I J ↔ Unique E :=
  (antiClone_iff_separation E I J).symm.trans (uniform_antiClone_iff_unique E I J h)

theorem unique_iff_exactly_one (m : Model) (E : m.D → Prop) (hne : ∃ x, E x) : Unique E ↔ ExactlyOne m E := by
  constructor
  · intro h
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,hx,fun y hy => h y x hy hx⟩
  · rintro ⟨x,_,h⟩ y z hy hz
    exact (h y hy).trans (h z hz).symm

-- The actual Phase XIV reduct has identical primitive rows and columns.
theorem original_root_uniform {X Y : Type} (S : Y → Y → Prop) :
    RootUniform (@esse X Y) (obsU X Y) (obsB X S) := by
  intro x y hx hy
  cases x with
  | inr a => exact False.elim hx
  | inl a =>
    cases y with
    | inr b => exact False.elim hy
    | inl b =>
      refine ⟨?_,?_,?_⟩
      · intro u; rfl
      · intro t z; cases z <;> rfl
      · intro t z; cases z <;> rfl

theorem original_antiClone_iff_unique {X Y : Type} (S : Y → Y → Prop) (hne : Nonempty X) :
    AntiClone (@esse X Y) (obsU X Y) (obsB X S) ↔ ExactlyOne (deep X S) (@esse X Y) := by
  obtain ⟨x⟩ := hne
  exact (uniform_antiClone_iff_unique _ _ _ (original_root_uniform S)).trans
    (unique_iff_exactly_one (deep X S) _ ⟨Sum.inl x,True.intro⟩)

theorem original_twin_not_antiClone {Y : Type} (S : Y → Y → Prop) :
    ¬ AntiClone (@esse Bool Y) (obsU Bool Y) (obsB Bool S) := by
  intro h
  exact UnifiedMetaphysicsPhase10.twin_not_unique S ((original_antiClone_iff_unique S ⟨false⟩).1 h)

-- Add a distinct observational incidence relation, not identified with
-- dependence or participation. Two symmetric roots remain possible.
abbrev Demo := Domain Bool Bool

def noEdges (_ _ : Bool) : Prop := False

def matchEdge : Demo → Demo → Prop
  | Sum.inl a, Sum.inr b => a = b
  | _, _ => False

def extraB : Bool → Demo → Demo → Prop
  | false => edge noEdges
  | true => matchEdge

theorem extra_antiClone : AntiClone (@esse Bool Bool) (obsU Bool Bool) extraB := by
  intro x y hx hy hs
  cases x with
  | inr a => exact False.elim hx
  | inl a =>
    cases y with
    | inr b => exact False.elim hy
    | inl b =>
      have h := hs.2.1 true (Sum.inr a)
      change (a = a ↔ b = a) at h
      exact congrArg (fun v : Bool => (Sum.inl v : Demo)) ((h.mp rfl).symm)

theorem extra_unary_uniform : ∀ x y : Demo, esse x → esse y → ∀ u, obsU Bool Bool u x ↔ obsU Bool Bool u y := by
  intro x y hx hy u
  exact ⟨fun _ => hy,fun _ => hx⟩

def flip : Demo → Demo
  | Sum.inl a => Sum.inl (!a)
  | Sum.inr a => Sum.inr (!a)

theorem flip_involutive : Function.Involutive flip := by
  intro x
  cases x with
  | inl a => cases a <;> rfl
  | inr a => cases a <;> rfl

theorem flip_unary (u : Unit) (x : Demo) : obsU Bool Bool u x ↔ obsU Bool Bool u (flip x) := by
  cases x <;> rfl

theorem flip_binary (b : Bool) (x y : Demo) : extraB b x y ↔ extraB b (flip x) (flip y) := by
  cases b with
  | false => cases x <;> cases y <;> rfl
  | true =>
    cases x with
    | inl a =>
      cases y with
      | inl c => rfl
      | inr c => cases a <;> cases c <;> simp [extraB,matchEdge,flip]
    | inr a => cases y <;> rfl

theorem extra_twin_indiscernible (f : SFormula Unit Bool) (hf : Scoped 1 f) (ρ σ : Nat → Demo)
    (hρ : ρ 0 = Sum.inl false) (hσ : σ 0 = Sum.inl true) :
    SEval (obsU Bool Bool) extraB ρ f ↔ SEval (obsU Bool Bool) extraB σ f := by
  apply unary_orbit_indiscernible _ _ flip flip_involutive.injective flip_involutive.surjective flip_unary flip_binary f hf ρ σ
  rw [hρ,hσ] <;> rfl

theorem extra_realization : RelationalRealization (deep Bool noEdges) (@esse Bool Bool) := by
  apply UnifiedMetaphysicsPhase12.twin_relational noEdges false
  · intro y h; exact h
  · intro u v w h k; exact h.elim
  · refine ⟨?_⟩
    intro x
    exact Acc.intro x (fun y h => h.elim)

theorem extra_plural_antiClone : RelationalRealization (deep Bool noEdges) (@esse Bool Bool) ∧
    AntiClone (@esse Bool Bool) (obsU Bool Bool) extraB ∧
    ¬ ExactlyOne (deep Bool noEdges) (@esse Bool Bool) :=
  ⟨extra_realization,extra_antiClone,UnifiedMetaphysicsPhase10.twin_not_unique noEdges⟩

theorem extra_not_uniform : ¬ RootUniform (@esse Bool Bool) (obsU Bool Bool) extraB := by
  intro h
  have hs := h (Sum.inl false) (Sum.inl true) True.intro True.intro
  have he := extra_antiClone (Sum.inl false) (Sum.inl true) True.intro True.intro hs
  have hbad : false = true := Sum.inl.inj he
  cases hbad

theorem extra_symmetry_not_clone :
    AntiClone (@esse Bool Bool) (obsU Bool Bool) extraB ∧
    (∀ u, obsU Bool Bool u (Sum.inl false) ↔ obsU Bool Bool u (Sum.inl true)) ∧
    (∀ (f : SFormula Unit Bool), Scoped 1 f → ∀ (ρ σ : Nat → Demo),
      ρ 0 = Sum.inl false → σ 0 = Sum.inl true →
      (SEval (obsU Bool Bool) extraB ρ f ↔ SEval (obsU Bool Bool) extraB σ f)) ∧
    ¬ ExactlyOne (deep Bool noEdges) (@esse Bool Bool) :=
  ⟨extra_antiClone,extra_unary_uniform _ _ True.intro True.intro,extra_twin_indiscernible,
    UnifiedMetaphysicsPhase10.twin_not_unique noEdges⟩

end OIT.UnifiedMetaphysicsPhase15

#print axioms OIT.UnifiedMetaphysicsPhase15.same_refl
#print axioms OIT.UnifiedMetaphysicsPhase15.same_symm
#print axioms OIT.UnifiedMetaphysicsPhase15.same_trans
#print axioms OIT.UnifiedMetaphysicsPhase15.same_binary_congruence
#print axioms OIT.UnifiedMetaphysicsPhase15.strong_kernel_same
#print axioms OIT.UnifiedMetaphysicsPhase15.class_eq_iff
#print axioms OIT.UnifiedMetaphysicsPhase15.class_surjective
#print axioms OIT.UnifiedMetaphysicsPhase15.reduced_unary
#print axioms OIT.UnifiedMetaphysicsPhase15.reduced_binary
#print axioms OIT.UnifiedMetaphysicsPhase15.canonical_strong
#print axioms OIT.UnifiedMetaphysicsPhase15.canonical_formula_transfer
#print axioms OIT.UnifiedMetaphysicsPhase15.quotient_no_duplicates
#print axioms OIT.UnifiedMetaphysicsPhase15.factor_commutes
#print axioms OIT.UnifiedMetaphysicsPhase15.factor_surjective
#print axioms OIT.UnifiedMetaphysicsPhase15.factor_strong
#print axioms OIT.UnifiedMetaphysicsPhase15.antiClone_iff_quotient_injective
#print axioms OIT.UnifiedMetaphysicsPhase15.antiClone_iff_all_strong_injective
#print axioms OIT.UnifiedMetaphysicsPhase15.antiClone_iff_separation
#print axioms OIT.UnifiedMetaphysicsPhase15.unique_implies_antiClone
#print axioms OIT.UnifiedMetaphysicsPhase15.uniform_antiClone_iff_unique
#print axioms OIT.UnifiedMetaphysicsPhase15.uniform_separation_iff_unique
#print axioms OIT.UnifiedMetaphysicsPhase15.unique_iff_exactly_one
#print axioms OIT.UnifiedMetaphysicsPhase15.original_root_uniform
#print axioms OIT.UnifiedMetaphysicsPhase15.original_antiClone_iff_unique
#print axioms OIT.UnifiedMetaphysicsPhase15.original_twin_not_antiClone
#print axioms OIT.UnifiedMetaphysicsPhase15.extra_antiClone
#print axioms OIT.UnifiedMetaphysicsPhase15.extra_unary_uniform
#print axioms OIT.UnifiedMetaphysicsPhase15.flip_involutive
#print axioms OIT.UnifiedMetaphysicsPhase15.flip_unary
#print axioms OIT.UnifiedMetaphysicsPhase15.flip_binary
#print axioms OIT.UnifiedMetaphysicsPhase15.extra_twin_indiscernible
#print axioms OIT.UnifiedMetaphysicsPhase15.extra_realization
#print axioms OIT.UnifiedMetaphysicsPhase15.extra_plural_antiClone
#print axioms OIT.UnifiedMetaphysicsPhase15.extra_not_uniform
#print axioms OIT.UnifiedMetaphysicsPhase15.extra_symmetry_not_clone
#eval Lean.versionString

/- Phase XVI: rigidity, root orbits, and observational enrichment.
   Rigidity is relative to a signature. The auxiliary ordering is not
   identified with ontological dependence or intrinsic individuation. -/
namespace OIT.UnifiedMetaphysicsPhase16
open OIT
open OIT.UnifiedMetaphysicsPhase15 (Same AntiClone RootUniform Unique same_refl same_symm same_binary_congruence)
open OIT.UnifiedMetaphysicsPhase14 (obsU obsB cloneMap clone_surjective clone_esse clone_edge)
open OIT.UnifiedMetaphysicsPhase10 (Domain deep esse edge ExactDerived)
open OIT.UnifiedMetaphysicsPhase12 (RelationalRealization)
open OIT.ThomisticAudit (ExactlyOne)
open OIT.StructuralIndiscernibilityAudit (SFormula SEval Scoped unary_orbit_indiscernible)

structure Auto {X U B : Type} (I : U → X → Prop) (J : B → X → X → Prop) (s : X → X) : Prop where
  injective : Function.Injective s
  surjective : Function.Surjective s
  unary : ∀ u x, I u x ↔ I u (s x)
  binary : ∀ b x y, J b x y ↔ J b (s x) (s y)

def Rigid {X U B : Type} (I : U → X → Prop) (J : B → X → X → Prop) : Prop :=
  ∀ s, Auto I J s → ∀ x, s x = x

def RootRigid {X U B : Type} (E : X → Prop) (I : U → X → Prop) (J : B → X → X → Prop) : Prop :=
  ∀ s, Auto I J s → ∀ x, E x → s x = x

def RootOrbit {X U B : Type} (E : X → Prop) (I : U → X → Prop) (J : B → X → X → Prop) : Prop :=
  ∀ x y, E x → E y → ∃ s, Auto I J s ∧ s x = y

def RootPreserved {X U B : Type} (E : X → Prop) (I : U → X → Prop) (J : B → X → X → Prop) : Prop :=
  ∀ s, Auto I J s → ∀ x, E x → E (s x)

theorem rigid_implies_rootRigid {X U B : Type} {E : X → Prop} {I : U → X → Prop} {J : B → X → X → Prop}
    (h : Rigid I J) : RootRigid E I J := fun s hs x _ => h s hs x

theorem orbit_rigid_implies_unique {X U B : Type} {E : X → Prop} {I : U → X → Prop} {J : B → X → X → Prop}
    (ho : RootOrbit E I J) (hr : RootRigid E I J) : Unique E := by
  intro x y hx hy
  obtain ⟨s,hs,hxy⟩ := ho x y hx hy
  exact (hr s hs x hx).symm.trans hxy

theorem unique_implies_rootRigid {X U B : Type} {E : X → Prop} {I : U → X → Prop} {J : B → X → X → Prop}
    (hp : RootPreserved E I J) (hu : Unique E) : RootRigid E I J :=
  fun s hs x hx => hu (s x) x (hp s hs x hx) hx

theorem orbit_rootRigid_iff_unique {X U B : Type} {E : X → Prop} {I : U → X → Prop} {J : B → X → X → Prop}
    (hp : RootPreserved E I J) (ho : RootOrbit E I J) : RootRigid E I J ↔ Unique E :=
  ⟨orbit_rigid_implies_unique ho,unique_implies_rootRigid hp⟩

-- Every pair of relational duplicates admits its own transposition.
theorem exchange_same {X U B : Type} {I : U → X → Prop} {J : B → X → X → Prop} {a b : X}
    (h : Same I J a b) (x : X) : Same I J x (UnifiedMetaphysicsPhase3.exchange a b x) := by
  classical
  by_cases ha : x = a
  · subst x
    simpa only [UnifiedMetaphysicsPhase3.exchange_left] using h
  · by_cases hb : x = b
    · subst x
      simpa [UnifiedMetaphysicsPhase3.exchange,ha] using (same_symm h)
    · simpa [UnifiedMetaphysicsPhase3.exchange,ha,hb] using (same_refl I J x)

theorem clone_exchange_auto {X U B : Type} {I : U → X → Prop} {J : B → X → X → Prop} {a b : X}
    (h : Same I J a b) : Auto I J (UnifiedMetaphysicsPhase3.exchange a b) := by
  have hi : Function.Involutive (UnifiedMetaphysicsPhase3.exchange a b) :=
    UnifiedMetaphysicsPhase3.exchange_involutive a b
  exact ⟨hi.injective,hi.surjective,fun u x => (exchange_same h x).1 u,
    fun t x y => same_binary_congruence (exchange_same h x) (exchange_same h y) t⟩

theorem rootRigid_implies_antiClone {X U B : Type} {E : X → Prop} {I : U → X → Prop} {J : B → X → X → Prop}
    (hr : RootRigid E I J) : AntiClone E I J := by
  intro x y hx _ h
  have he := hr _ (clone_exchange_auto h) x hx
  rw [UnifiedMetaphysicsPhase3.exchange_left] at he
  exact he.symm

theorem uniform_implies_orbit {X U B : Type} {E : X → Prop} {I : U → X → Prop} {J : B → X → X → Prop}
    (h : RootUniform E I J) : RootOrbit E I J := by
  intro x y hx hy
  exact ⟨_,clone_exchange_auto (h x y hx hy),UnifiedMetaphysicsPhase3.exchange_left x y⟩

theorem original_root_preserved (X Y : Type) (S : Y → Y → Prop) :
    RootPreserved (@esse X Y) (obsU X Y) (obsB X S) := by
  intro s hs x hx
  exact (hs.unary () x).mp hx

theorem original_root_orbit (X Y : Type) (S : Y → Y → Prop) :
    RootOrbit (@esse X Y) (obsU X Y) (obsB X S) :=
  uniform_implies_orbit (UnifiedMetaphysicsPhase15.original_root_uniform S)

theorem original_rootRigid_iff_unique {X Y : Type} (S : Y → Y → Prop) (hX : Nonempty X) :
    RootRigid (@esse X Y) (obsU X Y) (obsB X S) ↔ ExactlyOne (deep X S) (@esse X Y) := by
  obtain ⟨a⟩ := hX
  exact (orbit_rootRigid_iff_unique (original_root_preserved X Y S) (original_root_orbit X Y S)).trans
    (UnifiedMetaphysicsPhase15.unique_iff_exactly_one (deep X S) _ ⟨Sum.inl a,True.intro⟩)

-- Well-founded, predecessor-extensional relations are rigid. This is a
-- semantic sufficient condition, not a claim that WF is a first-order axiom.
def PredExtensional {X : Type} (R : X → X → Prop) : Prop :=
  ∀ x y, (∀ z, R z x ↔ R z y) → x = y

theorem wf_extensional_fixed {X : Type} {R : X → X → Prop} (hw : WellFounded R) (he : PredExtensional R)
    (s : X → X) (hs : Function.Surjective s) (hR : ∀ x y, R x y ↔ R (s x) (s y)) : ∀ x, s x = x := by
  intro x
  refine hw.induction (C := fun x => s x = x) x ?_
  intro a ih
  apply (he a (s a) ?_).symm
  intro z
  constructor
  · intro h
    have hh := (hR z a).mp h
    rw [ih z h] at hh
    exact hh
  · intro h
    obtain ⟨y,hy⟩ := hs z
    have hh : R y a := (hR y a).mpr (by rw [hy]; exact h)
    have hz : z = y := hy.symm.trans (ih y hh)
    rw [hz]
    exact hh

theorem wf_extensional_rigid {X U B : Type} (I : U → X → Prop) (J : B → X → X → Prop) (b : B)
    (hw : WellFounded (J b)) (he : PredExtensional (J b)) : Rigid I J := by
  intro s hs
  exact wf_extensional_fixed hw he s hs.surjective (hs.binary b)

theorem rank_pred_extensional {X : Type} (r : X → Nat) (hi : Function.Injective r) :
    PredExtensional (fun x y => r x < r y) := by
  intro x y h
  apply hi
  apply Nat.le_antisymm
  · by_contra hn
    have hyx : r y < r x := by omega
    have hh := (h y).mp hyx
    exact (Nat.lt_irrefl _ hh)
  · by_contra hn
    have hxy : r x < r y := by omega
    have hh := (h x).mpr hxy
    exact (Nat.lt_irrefl _ hh)

-- One extra binary symbol denotes an ordering of the domain. It does
-- not add edges to the actual dependence relation.
def orderedB {X Y : Type} (S : Y → Y → Prop) (r : Domain X Y → Nat) : Bool → Domain X Y → Domain X Y → Prop
  | false => edge S
  | true => fun x y => r x < r y

theorem ordered_rigid {X Y : Type} (S : Y → Y → Prop) (r : Domain X Y → Nat) (hi : Function.Injective r) :
    Rigid (obsU X Y) (orderedB S r) := by
  apply wf_extensional_rigid _ _ true
  · exact (measure r).wf
  · exact rank_pred_extensional r hi

theorem ordered_preserves_reduct {X Y : Type} (S : Y → Y → Prop) (r : Domain X Y → Nat) (x y : Domain X Y) :
    orderedB S r false x y ↔ obsB X S () x y := Iff.rfl

theorem ordered_auto_restricts {X Y : Type} {S : Y → Y → Prop} {r : Domain X Y → Nat} {s : Domain X Y → Domain X Y}
    (h : Auto (obsU X Y) (orderedB S r) s) : Auto (obsU X Y) (obsB X S) s :=
  ⟨h.injective,h.surjective,h.unary,fun _ x y => h.binary false x y⟩

theorem rigid_realization {X Y : Type} (S : Y → Y → Prop) (a : X) (b : Y)
    (hi : ∀ y, ¬ S y y) (ht : ∀ u v w, S u v → S v w → S u w) (hw : WellFounded S)
    (r : Domain X Y → Nat) (hr : Function.Injective r) :
    RelationalRealization (deep X S) (@esse X Y) ∧ Rigid (obsU X Y) (orderedB S r) := by
  exact ⟨(UnifiedMetaphysicsPhase12.relational_realization_iff _ _).2
    (UnifiedMetaphysicsPhase11.family_strong S X a b hi ht hw),ordered_rigid S r hr⟩

-- The explicit ranks put the roots first and retain the same receiver
-- order in both models. A countable derived domain suffices.
def oneRank {Y : Type} (r : Y → Nat) : Domain Unit Y → Nat
  | Sum.inl _ => 0
  | Sum.inr y => r y + 1

def twoRank {Y : Type} (r : Y → Nat) : Domain Bool Y → Nat
  | Sum.inl false => 0
  | Sum.inl true => 1
  | Sum.inr y => r y + 2

theorem oneRank_injective {Y : Type} {r : Y → Nat} (hi : Function.Injective r) : Function.Injective (oneRank r) := by
  intro x y h
  cases x with
  | inl a =>
    cases y with
    | inl b => cases a; cases b; rfl
    | inr b =>
      change 0 = r b + 1 at h
      omega
  | inr a =>
    cases y with
    | inl b =>
      change r a + 1 = 0 at h
      omega
    | inr b =>
      have he : r a = r b := by change r a + 1 = r b + 1 at h; omega
      rw [hi he]

theorem twoRank_injective {Y : Type} {r : Y → Nat} (hi : Function.Injective r) : Function.Injective (twoRank r) := by
  intro x y h
  cases x with
  | inl a =>
    cases y with
    | inl b => cases a <;> cases b <;> simp [twoRank] at h ⊢
    | inr b =>
      cases a
      · change 0 = r b + 2 at h; omega
      · change 1 = r b + 2 at h; omega
  | inr a =>
    cases y with
    | inl b =>
      cases b
      · change r a + 2 = 0 at h; omega
      · change r a + 2 = 1 at h; omega
    | inr b =>
      have he : r a = r b := by change r a + 2 = r b + 2 at h; omega
      rw [hi he]

theorem fixed_derived_rigid_independence {Y : Type} (S : Y → Y → Prop) (b : Y)
    (hi : ∀ y, ¬ S y y) (ht : ∀ u v w, S u v → S v w → S u w) (hw : WellFounded S)
    (r : Y → Nat) (hr : Function.Injective r) :
    (RelationalRealization (deep Unit S) (@esse Unit Y) ∧ ExactDerived (deep Unit S) (@esse Unit Y) S ∧
      Rigid (obsU Unit Y) (orderedB S (oneRank r)) ∧ ExactlyOne (deep Unit S) (@esse Unit Y)) ∧
    (RelationalRealization (deep Bool S) (@esse Bool Y) ∧ ExactDerived (deep Bool S) (@esse Bool Y) S ∧
      Rigid (obsU Bool Y) (orderedB S (twoRank r)) ∧ ¬ ExactlyOne (deep Bool S) (@esse Bool Y)) := by
  exact ⟨⟨UnifiedMetaphysicsPhase12.single_relational S b hi ht hw,UnifiedMetaphysicsPhase10.exact_derived S Unit,
    ordered_rigid S _ (oneRank_injective hr),UnifiedMetaphysicsPhase10.single_unique S⟩,
    ⟨UnifiedMetaphysicsPhase12.twin_relational S b hi ht hw,UnifiedMetaphysicsPhase10.exact_derived S Bool,
    ordered_rigid S _ (twoRank_injective hr),UnifiedMetaphysicsPhase10.twin_not_unique S⟩⟩

-- Every positive finite root count can coexist with a rigid expansion.
def finiteRank (n : Nat) : Domain (Fin (n+1)) Unit → Nat
  | Sum.inl a => a.val
  | Sum.inr _ => n+1

theorem finiteRank_injective (n : Nat) : Function.Injective (finiteRank n) := by
  intro x y h
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      have he : a.val = b.val := h
      have hab : a = b := Fin.ext he
      rw [hab]
    | inr b =>
      change a.val = n+1 at h
      exact False.elim ((ne_of_lt a.isLt) h)
  | inr a =>
    cases y with
    | inl b =>
      change n+1 = b.val at h
      exact False.elim ((ne_of_lt b.isLt) h.symm)
    | inr b => cases a; cases b; rfl

def infiniteRank : Domain Nat Unit → Nat
  | Sum.inl n => n + 1
  | Sum.inr _ => 0

theorem infiniteRank_injective : Function.Injective infiniteRank := by
  intro x y h
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      have he : a = b := by change a + 1 = b + 1 at h; omega
      rw [he]
    | inr b => change a + 1 = 0 at h; omega
  | inr a =>
    cases y with
    | inl b => change 0 = b + 1 at h; omega
    | inr b => cases a; cases b; rfl

def emptyRel {X : Type} (_ _ : X) : Prop := False

theorem empty_wf (X : Type) : WellFounded (@emptyRel X) :=
  ⟨fun x => Acc.intro x (fun _ h => False.elim h)⟩

theorem every_positive_finite_rigid (n : Nat) :
    RelationalRealization (deep (Fin (n+1)) (@emptyRel Unit)) (@esse (Fin (n+1)) Unit) ∧
    Rigid (obsU (Fin (n+1)) Unit) (orderedB (@emptyRel Unit) (finiteRank n)) ∧
    Nonempty (Fin (n+1) ≃ {x : Domain (Fin (n+1)) Unit // esse x}) := by
  have h := rigid_realization (@emptyRel Unit) (0 : Fin (n+1)) () (fun _ h => h)
    (fun _ _ _ h _ => False.elim h) (empty_wf Unit) (finiteRank n) (finiteRank_injective n)
  exact ⟨h.1,h.2,⟨UnifiedMetaphysicsPhase10.rootEquiv (Fin (n+1)) Unit⟩⟩

theorem countably_infinite_rigid :
    RelationalRealization (deep Nat (@emptyRel Unit)) (@esse Nat Unit) ∧
    Rigid (obsU Nat Unit) (orderedB (@emptyRel Unit) infiniteRank) ∧
    Nonempty (Nat ≃ {x : Domain Nat Unit // esse x}) := by
  have h := rigid_realization (@emptyRel Unit) (0 : Nat) () (fun _ h => h)
    (fun _ _ _ h _ => False.elim h) (empty_wf Unit) infiniteRank infiniteRank_injective
  exact ⟨h.1,h.2,⟨UnifiedMetaphysicsPhase10.rootEquiv Nat Unit⟩⟩

-- Unique root need not make the entire old structure rigid: exchange
-- two receivers with no internal dependence.
def receiverFlip : Domain Unit Bool → Domain Unit Bool
  | Sum.inl a => Sum.inl a
  | Sum.inr b => Sum.inr (!b)

theorem receiverFlip_involutive : Function.Involutive receiverFlip := by
  intro x
  cases x with
  | inl a => rfl
  | inr b => cases b <;> rfl

theorem receiverFlip_auto : Auto (obsU Unit Bool) (obsB Unit (@emptyRel Bool)) receiverFlip := by
  refine ⟨receiverFlip_involutive.injective,receiverFlip_involutive.surjective,?_,?_⟩
  · intro u x; cases x <;> rfl
  · intro b x y; cases x <;> cases y <;> rfl

theorem unique_not_global_rigid : ExactlyOne (deep Unit (@emptyRel Bool)) (@esse Unit Bool) ∧
    ¬ Rigid (obsU Unit Bool) (obsB Unit (@emptyRel Bool)) := by
  refine ⟨UnifiedMetaphysicsPhase10.single_unique _,?_⟩
  intro h
  have he := h receiverFlip receiverFlip_auto (Sum.inr false)
  have hb : true = false := Sum.inr.inj he
  cases hb

def boolRank : Bool → Nat
  | false => 0
  | true => 1

-- Rigid plural expansion loses root orbit, although the original reduct
-- retains it and its parameter-free unary formulas cannot separate roots.
theorem rigid_plural_orbit_gap :
    RelationalRealization (deep Bool (@emptyRel Bool)) (@esse Bool Bool) ∧
    Rigid (obsU Bool Bool) (orderedB (@emptyRel Bool) (twoRank boolRank)) ∧
    RootOrbit (@esse Bool Bool) (obsU Bool Bool) (obsB Bool (@emptyRel Bool)) ∧
    ¬ RootOrbit (@esse Bool Bool) (obsU Bool Bool) (orderedB (@emptyRel Bool) (twoRank boolRank)) ∧
    ¬ ExactlyOne (deep Bool (@emptyRel Bool)) (@esse Bool Bool) := by
  have hi : Function.Injective boolRank := by intro x y h; cases x <;> cases y <;> simp_all [boolRank]
  have hr := ordered_rigid (@emptyRel Bool) (twoRank boolRank) (twoRank_injective hi)
  have hn := UnifiedMetaphysicsPhase10.twin_not_unique (@emptyRel Bool)
  refine ⟨UnifiedMetaphysicsPhase12.twin_relational _ false (fun _ h => h)
    (fun _ _ _ h _ => False.elim h) (empty_wf Bool),hr,original_root_orbit _ _ _,?_,hn⟩
  intro ho
  have hu := orbit_rigid_implies_unique ho (rigid_implies_rootRigid hr)
  exact hn ((UnifiedMetaphysicsPhase15.unique_iff_exactly_one (deep Bool (@emptyRel Bool)) _
    ⟨(Sum.inl false : Domain Bool Bool),True.intro⟩).mp hu)

-- The extra rank relation changes first-order expressiveness: the first
-- root has a root above it; the second does not. No constants or equality
-- symbol are needed in this separating formula.
def rootAbove (x : Domain Bool Bool) : Prop :=
  ∃ y, esse y ∧ orderedB (@emptyRel Bool) (twoRank boolRank) true x y

theorem rootAbove_left : rootAbove (Sum.inl false) := by
  exact ⟨Sum.inl true,True.intro,by change 0 < 1; decide⟩

theorem rootAbove_right : ¬ rootAbove (Sum.inl true) := by
  rintro ⟨y,hy,hr⟩
  cases y with
  | inr b => exact hy
  | inl b => cases b <;> simp [orderedB,twoRank] at hr

theorem original_unary_indiscernible {X Y : Type} (S : Y → Y → Prop) (x y : Domain X Y)
    (hx : esse x) (hy : esse y) (f : SFormula Unit Unit) (hf : Scoped 1 f)
    (ρ σ : Nat → Domain X Y) (hρ : ρ 0 = x) (hσ : σ 0 = y) :
    SEval (obsU X Y) (obsB X S) ρ f ↔ SEval (obsU X Y) (obsB X S) σ f := by
  obtain ⟨s,hs,hxy⟩ := original_root_orbit X Y S x y hx hy
  apply unary_orbit_indiscernible _ _ s hs.injective hs.surjective hs.unary hs.binary f hf ρ σ
  rw [hρ,hσ,hxy]

end OIT.UnifiedMetaphysicsPhase16

#print axioms OIT.UnifiedMetaphysicsPhase16.rigid_implies_rootRigid
#print axioms OIT.UnifiedMetaphysicsPhase16.orbit_rigid_implies_unique
#print axioms OIT.UnifiedMetaphysicsPhase16.unique_implies_rootRigid
#print axioms OIT.UnifiedMetaphysicsPhase16.orbit_rootRigid_iff_unique
#print axioms OIT.UnifiedMetaphysicsPhase16.exchange_same
#print axioms OIT.UnifiedMetaphysicsPhase16.clone_exchange_auto
#print axioms OIT.UnifiedMetaphysicsPhase16.rootRigid_implies_antiClone
#print axioms OIT.UnifiedMetaphysicsPhase16.uniform_implies_orbit
#print axioms OIT.UnifiedMetaphysicsPhase16.original_root_preserved
#print axioms OIT.UnifiedMetaphysicsPhase16.original_root_orbit
#print axioms OIT.UnifiedMetaphysicsPhase16.original_rootRigid_iff_unique
#print axioms OIT.UnifiedMetaphysicsPhase16.wf_extensional_fixed
#print axioms OIT.UnifiedMetaphysicsPhase16.wf_extensional_rigid
#print axioms OIT.UnifiedMetaphysicsPhase16.rank_pred_extensional
#print axioms OIT.UnifiedMetaphysicsPhase16.ordered_rigid
#print axioms OIT.UnifiedMetaphysicsPhase16.ordered_preserves_reduct
#print axioms OIT.UnifiedMetaphysicsPhase16.ordered_auto_restricts
#print axioms OIT.UnifiedMetaphysicsPhase16.rigid_realization
#print axioms OIT.UnifiedMetaphysicsPhase16.oneRank_injective
#print axioms OIT.UnifiedMetaphysicsPhase16.twoRank_injective
#print axioms OIT.UnifiedMetaphysicsPhase16.fixed_derived_rigid_independence
#print axioms OIT.UnifiedMetaphysicsPhase16.finiteRank_injective
#print axioms OIT.UnifiedMetaphysicsPhase16.infiniteRank_injective
#print axioms OIT.UnifiedMetaphysicsPhase16.empty_wf
#print axioms OIT.UnifiedMetaphysicsPhase16.every_positive_finite_rigid
#print axioms OIT.UnifiedMetaphysicsPhase16.countably_infinite_rigid
#print axioms OIT.UnifiedMetaphysicsPhase16.receiverFlip_involutive
#print axioms OIT.UnifiedMetaphysicsPhase16.receiverFlip_auto
#print axioms OIT.UnifiedMetaphysicsPhase16.unique_not_global_rigid
#print axioms OIT.UnifiedMetaphysicsPhase16.rigid_plural_orbit_gap
#print axioms OIT.UnifiedMetaphysicsPhase16.rootAbove_left
#print axioms OIT.UnifiedMetaphysicsPhase16.rootAbove_right
#print axioms OIT.UnifiedMetaphysicsPhase16.original_unary_indiscernible
#eval Lean.versionString

/- Phase XVII: categoricity is a property of a theory, not an assertion
   of the number of roots. Full FOL with identity detects exact root count;
   the equality-free reduct need not. All models below are small, nonempty
   relational structures with one unary and one binary symbol. -/
namespace OIT.UnifiedMetaphysicsPhase17
open OIT
open OIT.DyadicV4 (push push_map)
open OIT.StructuralIndiscernibilityAudit (SFormula SEval Scoped scoped_eval_agree)
open OIT.UnifiedMetaphysicsPhase10 (Domain deep esse edge ExactDerived)
open OIT.UnifiedMetaphysicsPhase12 (RelationalRealization)
open OIT.UnifiedMetaphysicsPhase14 (EqFree clone_formula_transfer collapse)
open OIT.ThomisticAudit (ExactlyOne)

structure Reduct where
  D : Type
  inhabited : Nonempty D
  E : D → Prop
  R : D → D → Prop

abbrev Form := SFormula Unit Unit
abbrev Theory := Form → Prop

def U (A : Reduct) : Unit → A.D → Prop := fun _ => A.E
def B (A : Reduct) : Unit → A.D → A.D → Prop := fun _ => A.R
def Sat (A : Reduct) (f : Form) : Prop := ∀ ρ, SEval (U A) (B A) ρ f
def Models (T : Theory) (A : Reduct) : Prop := ∀ f, T f → Sat A f
def One (A : Reduct) : Prop := ∃ x, A.E x ∧ ∀ y, A.E y → y = x
def Two (A : Reduct) : Prop := ∃ x y, A.E x ∧ A.E y ∧ x ≠ y ∧ ∀ z, A.E z → z = x ∨ z = y
def OneReceiver (A : Reduct) : Prop := ∃ x, ¬ A.E x ∧ ∀ y, ¬ A.E y → y = x
def Flat (A : Reduct) : Prop := ∀ x y, A.R x y ↔ A.E x ∧ ¬ A.E y

def Isomorphic (A C : Reduct) : Prop :=
  ∃ e : A.D ≃ C.D, (∀ x, A.E x ↔ C.E (e x)) ∧ (∀ x y, A.R x y ↔ C.R (e x) (e y))
def Categorical (T : Theory) : Prop := ∀ A C, Models T A → Models T C → Isomorphic A C
def Satisfiable (T : Theory) : Prop := ∃ A, Models T A
def ElemEq (A C : Reduct) : Prop := ∀ f, Scoped 0 f → (Sat A f ↔ Sat C f)
def EqFreeElemEq (A C : Reduct) : Prop := ∀ f, Scoped 0 f → EqFree f → (Sat A f ↔ Sat C f)
def SemComplete (T : Theory) : Prop := ∀ A C, Models T A → Models T C → ElemEq A C

theorem iso_refl (A : Reduct) : Isomorphic A A := ⟨Equiv.refl _,fun _ => Iff.rfl,fun _ _ => Iff.rfl⟩

theorem iso_symm {A C : Reduct} (h : Isomorphic A C) : Isomorphic C A := by
  obtain ⟨e,he,hr⟩ := h
  refine ⟨e.symm,?_,?_⟩
  · intro x
    have hh := (he (e.symm x)).symm
    simpa only [Equiv.apply_symm_apply] using hh
  · intro x y
    have hh := (hr (e.symm x) (e.symm y)).symm
    simpa only [Equiv.apply_symm_apply] using hh

theorem iso_trans {A C D : Reduct} (h : Isomorphic A C) (k : Isomorphic C D) : Isomorphic A D := by
  obtain ⟨e,he,hr⟩ := h
  obtain ⟨g,hg,hs⟩ := k
  exact ⟨e.trans g,fun x => (he x).trans (hg (e x)),fun x y => (hr x y).trans (hs (e x) (e y))⟩

theorem iso_one {A C : Reduct} (h : Isomorphic A C) : One A ↔ One C := by
  obtain ⟨e,he,_⟩ := h
  constructor
  · rintro ⟨x,hx,h⟩
    refine ⟨e x,(he x).mp hx,?_⟩
    intro y hy
    obtain ⟨z,rfl⟩ := e.surjective y
    exact congrArg e (h z ((he z).mpr hy))
  · rintro ⟨x,hx,h⟩
    obtain ⟨z,rfl⟩ := e.surjective x
    exact ⟨z,(he z).mpr hx,fun y hy => e.injective (h (e y) ((he y).mp hy))⟩

theorem iso_formula_transfer {A C : Reduct} (e : A.D ≃ C.D)
    (he : ∀ x, A.E x ↔ C.E (e x)) (hr : ∀ x y, A.R x y ↔ C.R (e x) (e y)) :
    ∀ (f : Form) (ρ : Nat → A.D), SEval (U A) (B A) ρ f ↔ SEval (U C) (B C) (fun n => e (ρ n)) f := by
  intro f
  induction f with
  | unary u i => intro ρ; exact he (ρ i)
  | binary b i j => intro ρ; exact hr (ρ i) (ρ j)
  | equal i j => intro ρ; exact ⟨fun h => congrArg e h,fun h => e.injective h⟩
  | bot => intro ρ; rfl
  | imp f g ihf ihg =>
    intro ρ
    change (SEval (U A) (B A) ρ f → SEval (U A) (B A) ρ g) ↔
      (SEval (U C) (B C) (fun n => e (ρ n)) f → SEval (U C) (B C) (fun n => e (ρ n)) g)
    exact ⟨fun h hf => (ihg ρ).mp (h ((ihf ρ).mpr hf)),fun h hf => (ihg ρ).mpr (h ((ihf ρ).mp hf))⟩
  | all f ih =>
    intro ρ
    change (∀ x, SEval (U A) (B A) (push x ρ) f) ↔
      (∀ y, SEval (U C) (B C) (push y (fun n => e (ρ n))) f)
    constructor
    · intro h y
      obtain ⟨x,rfl⟩ := e.surjective y
      rw [← push_map (fun x => e x) x ρ]
      exact (ih (push x ρ)).mp (h x)
    · intro h x
      apply (ih (push x ρ)).mpr
      rw [push_map (fun x => e x) x ρ]
      exact h (e x)

theorem sentence_agree (A : Reduct) (f : Form) (hf : Scoped 0 f) (ρ σ : Nat → A.D) :
    SEval (U A) (B A) ρ f ↔ SEval (U A) (B A) σ f :=
  scoped_eval_agree _ _ f 0 ρ σ hf (fun n hn => False.elim (Nat.not_lt_zero n hn))

theorem iso_elemEq {A C : Reduct} (h : Isomorphic A C) : ElemEq A C := by
  obtain ⟨e,he,hr⟩ := h
  intro f hf
  obtain ⟨a⟩ := A.inhabited
  have htr := iso_formula_transfer e he hr f (fun _ => a)
  constructor
  · intro ha σ
    exact (sentence_agree C f hf _ σ).mp (htr.mp (ha _))
  · intro hc ρ
    exact (sentence_agree A f hf _ ρ).mp (htr.mpr (hc _))

theorem categorical_complete {T : Theory} (h : Categorical T) : SemComplete T :=
  fun A C ha hc => iso_elemEq (h A C ha hc)

theorem categorical_fixes_one {T : Theory} (h : Categorical T) (A C : Reduct)
    (ha : Models T A) (hc : Models T C) : One A ↔ One C := iso_one (h A C ha hc)

-- Actual object-language formulas, with de Bruijn indices and equality.
def negF (f : Form) : Form := .imp f .bot
def andF (f g : Form) : Form := negF (.imp f (negF g))
def orF (f g : Form) : Form := .imp (negF f) g
def exF (f : Form) : Form := negF (.all (negF f))
def iffF (f g : Form) : Form := andF (.imp f g) (.imp g f)

theorem eval_neg (A : Reduct) (ρ : Nat → A.D) (f : Form) :
    SEval (U A) (B A) ρ (negF f) ↔ ¬ SEval (U A) (B A) ρ f := Iff.rfl

theorem eval_and (A : Reduct) (ρ : Nat → A.D) (f g : Form) :
    SEval (U A) (B A) ρ (andF f g) ↔ SEval (U A) (B A) ρ f ∧ SEval (U A) (B A) ρ g := by
  classical
  change ¬ (SEval (U A) (B A) ρ f → ¬ SEval (U A) (B A) ρ g) ↔ _
  tauto

theorem eval_or (A : Reduct) (ρ : Nat → A.D) (f g : Form) :
    SEval (U A) (B A) ρ (orF f g) ↔ SEval (U A) (B A) ρ f ∨ SEval (U A) (B A) ρ g := by
  classical
  change (¬ SEval (U A) (B A) ρ f → SEval (U A) (B A) ρ g) ↔ _
  tauto

theorem eval_exists (A : Reduct) (ρ : Nat → A.D) (f : Form) :
    SEval (U A) (B A) ρ (exF f) ↔ ∃ x, SEval (U A) (B A) (push x ρ) f := by
  classical
  change (¬ ∀ x, ¬ SEval (U A) (B A) (push x ρ) f) ↔ _
  simp

theorem eval_iff (A : Reduct) (ρ : Nat → A.D) (f g : Form) :
    SEval (U A) (B A) ρ (iffF f g) ↔ (SEval (U A) (B A) ρ f ↔ SEval (U A) (B A) ρ g) := by
  rw [iffF,eval_and]
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.mp,h.mpr⟩⟩

def oneF : Form := exF (andF (.unary () 0) (.all (.imp (.unary () 0) (.equal 0 1))))
def twoF : Form := exF (exF (andF (.unary () 1) (andF (.unary () 0)
  (andF (negF (.equal 1 0)) (.all (.imp (.unary () 0) (orF (.equal 0 2) (.equal 0 1))))))))
def receiverF : Form := exF (andF (negF (.unary () 0)) (.all (.imp (negF (.unary () 0)) (.equal 0 1))))
def flatF : Form := .all (.all (iffF (.binary () 1 0) (andF (.unary () 1) (negF (.unary () 0)))))

theorem one_scoped : Scoped 0 oneF := by simp [oneF,exF,andF,negF,Scoped]
theorem two_scoped : Scoped 0 twoF := by simp [twoF,exF,andF,orF,negF,Scoped]
theorem receiver_scoped : Scoped 0 receiverF := by simp [receiverF,exF,andF,negF,Scoped]
theorem flat_scoped : Scoped 0 flatF := by simp [flatF,iffF,andF,negF,Scoped]

theorem one_eval (A : Reduct) (ρ : Nat → A.D) : SEval (U A) (B A) ρ oneF ↔ One A := by
  simp only [oneF,eval_exists,eval_and,SEval,push,U,One]

theorem two_eval (A : Reduct) (ρ : Nat → A.D) : SEval (U A) (B A) ρ twoF ↔ Two A := by
  simp only [twoF,eval_exists,eval_and,eval_or,eval_neg,SEval,push,U,Two]

theorem receiver_eval (A : Reduct) (ρ : Nat → A.D) : SEval (U A) (B A) ρ receiverF ↔ OneReceiver A := by
  simp only [receiverF,eval_exists,eval_and,eval_neg,SEval,push,U,OneReceiver]

theorem flat_eval (A : Reduct) (ρ : Nat → A.D) : SEval (U A) (B A) ρ flatF ↔ Flat A := by
  simp only [flatF,eval_iff,eval_and,eval_neg,SEval,push,U,B,Flat]

theorem sat_iff_of_eval (A : Reduct) (f : Form) (P : Prop)
    (h : ∀ ρ, SEval (U A) (B A) ρ f ↔ P) : Sat A f ↔ P := by
  obtain ⟨a⟩ := A.inhabited
  exact ⟨fun hs => (h (fun _ => a)).mp (hs _),fun hp ρ => (h ρ).mpr hp⟩

theorem one_sat (A : Reduct) : Sat A oneF ↔ One A := sat_iff_of_eval A _ _ (one_eval A)
theorem two_sat (A : Reduct) : Sat A twoF ↔ Two A := sat_iff_of_eval A _ _ (two_eval A)
theorem receiver_sat (A : Reduct) : Sat A receiverF ↔ OneReceiver A := sat_iff_of_eval A _ _ (receiver_eval A)
theorem flat_sat (A : Reduct) : Sat A flatF ↔ Flat A := sat_iff_of_eval A _ _ (flat_eval A)

theorem elemEq_one {A C : Reduct} (h : ElemEq A C) : One A ↔ One C :=
  (one_sat A).symm.trans ((h oneF one_scoped).trans (one_sat C))

theorem two_not_one {A : Reduct} (h : Two A) : ¬ One A := by
  rintro ⟨a,ha,hu⟩
  obtain ⟨x,y,hx,hy,hn,_⟩ := h
  exact hn ((hu x hx).trans (hu y hy).symm)

theorem differing_one_not_elemEq {A C : Reduct} (ha : One A) (hc : ¬ One C) : ¬ ElemEq A C :=
  fun h => hc ((elemEq_one h).mp ha)

theorem varying_theory_not_complete {T : Theory} (A C : Reduct) (ha : Models T A) (hc : Models T C)
    (h₁ : One A) (h₂ : ¬ One C) : ¬ SemComplete T :=
  fun h => differing_one_not_elemEq h₁ h₂ (h A C ha hc)

theorem varying_theory_not_categorical {T : Theory} (A C : Reduct) (ha : Models T A) (hc : Models T C)
    (h₁ : One A) (h₂ : ¬ One C) : ¬ Categorical T :=
  fun h => varying_theory_not_complete A C ha hc h₁ h₂ (categorical_complete h)

-- Complete theory of a structure, not a claim of categoricity in general.
def FullTheory (A : Reduct) : Theory := fun f => Scoped 0 f ∧ Sat A f

theorem sat_neg_iff (A : Reduct) (f : Form) (hf : Scoped 0 f) : Sat A (negF f) ↔ ¬ Sat A f := by
  constructor
  · intro hn hp
    obtain ⟨a⟩ := A.inhabited
    exact (eval_neg A (fun _ => a) f).mp (hn _) (hp _)
  · intro hn ρ
    apply (eval_neg A ρ f).mpr
    intro hp
    apply hn
    intro σ
    exact (sentence_agree A f hf ρ σ).mp hp

theorem fullTheory_models_iff (A C : Reduct) : Models (FullTheory A) C ↔ ElemEq A C := by
  constructor
  · intro h f hf
    constructor
    · intro ha; exact h f ⟨hf,ha⟩
    · intro hc
      classical
      by_contra hn
      have hscope : Scoped 0 (negF f) := ⟨hf,True.intro⟩
      have hneg := h (negF f) ⟨hscope,(sat_neg_iff A f hf).mpr hn⟩
      exact ((sat_neg_iff C f hf).mp hneg) hc
  · intro h f hf; exact (h f hf.1).mp hf.2

theorem fullTheory_complete (A : Reduct) : SemComplete (FullTheory A) := by
  intro C D hc hd f hf
  exact (((fullTheory_models_iff A C).mp hc) f hf).symm.trans (((fullTheory_models_iff A D).mp hd) f hf)

-- Concrete finite theories: exactly 1 or 2 roots, exactly 1 receiver,
-- and a fully specified dependence relation. No constants name roots.
def TOne : Theory := fun f => f = oneF ∨ f = receiverF ∨ f = flatF
def TTwo : Theory := fun f => f = twoF ∨ f = receiverF ∨ f = flatF

theorem one_models_iff (A : Reduct) : Models TOne A ↔ One A ∧ OneReceiver A ∧ Flat A := by
  constructor
  · intro h
    exact ⟨(one_sat A).mp (h _ (Or.inl rfl)),(receiver_sat A).mp (h _ (Or.inr (Or.inl rfl))),
      (flat_sat A).mp (h _ (Or.inr (Or.inr rfl)))⟩
  · rintro ⟨ho,hr,hf⟩ f (h | h | h)
    · rw [h]; exact (one_sat A).mpr ho
    · rw [h]; exact (receiver_sat A).mpr hr
    · rw [h]; exact (flat_sat A).mpr hf

theorem two_models_iff (A : Reduct) : Models TTwo A ↔ Two A ∧ OneReceiver A ∧ Flat A := by
  constructor
  · intro h
    exact ⟨(two_sat A).mp (h _ (Or.inl rfl)),(receiver_sat A).mp (h _ (Or.inr (Or.inl rfl))),
      (flat_sat A).mp (h _ (Or.inr (Or.inr rfl)))⟩
  · rintro ⟨ho,hr,hf⟩ f (h | h | h)
    · rw [h]; exact (two_sat A).mpr ho
    · rw [h]; exact (receiver_sat A).mpr hr
    · rw [h]; exact (flat_sat A).mpr hf

def emptyRel {Y : Type} (_ _ : Y) : Prop := False
abbrev canonical (X : Type) : Reduct where
  D := Domain X Unit
  inhabited := ⟨Sum.inr ()⟩
  E := esse
  R := edge (@emptyRel Unit)

theorem canonical_receiver (X : Type) : OneReceiver (canonical X) := by
  refine ⟨Sum.inr (),fun h => h,?_⟩
  intro y hy
  cases y with
  | inl x => exact False.elim (hy True.intro)
  | inr z => cases z; rfl

theorem canonical_flat (X : Type) : Flat (canonical X) := by
  intro x y
  cases x <;> cases y <;> simp [canonical,esse,edge,emptyRel]

theorem canonical_one : One (canonical Unit) := by
  refine ⟨Sum.inl (),True.intro,?_⟩
  intro y hy
  cases y with
  | inl a => cases a; rfl
  | inr b => exact False.elim hy

theorem canonical_two : Two (canonical Bool) := by
  refine ⟨Sum.inl false,Sum.inl true,True.intro,True.intro,?_,?_⟩
  · intro h; have he : false = true := Sum.inl.inj h; cases he
  · intro z hz
    cases z with
    | inl b =>
      cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
    | inr b => exact False.elim hz

theorem canonical_one_model : Models TOne (canonical Unit) :=
  (one_models_iff _).mpr ⟨canonical_one,canonical_receiver _,canonical_flat _⟩
theorem canonical_two_model : Models TTwo (canonical Bool) :=
  (two_models_iff _).mpr ⟨canonical_two,canonical_receiver _,canonical_flat _⟩

-- Construct explicit bijections, using the unique receiver and all roots.
theorem one_canonical_iso (A : Reduct) (ho : One A) (hc : OneReceiver A) (hf : Flat A) :
    Isomorphic (canonical Unit) A := by
  classical
  obtain ⟨a,ha,hu⟩ := ho
  obtain ⟨c,hc,hv⟩ := hc
  let e : Domain Unit Unit → A.D := fun x => match x with | Sum.inl _ => a | Sum.inr _ => c
  have hi : Function.Injective e := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => cases x; cases y; rfl
      | inr y => change a = c at h; exact False.elim (hc (h ▸ ha))
    | inr x =>
      cases y with
      | inl y => change c = a at h; exact False.elim (hc (h.symm ▸ ha))
      | inr y => cases x; cases y; rfl
  have hs : Function.Surjective e := by
    intro x
    by_cases hx : A.E x
    · exact ⟨Sum.inl (), (hu x hx).symm⟩
    · exact ⟨Sum.inr (), (hv x hx).symm⟩
  have he : ∀ x, (canonical Unit).E x ↔ A.E (e x) := by
    intro x; cases x <;> simp [canonical,esse,e,ha,hc]
  refine ⟨Equiv.ofBijective e ⟨hi,hs⟩,he,?_⟩
  intro x y
  change (canonical Unit).R x y ↔ A.R (e x) (e y)
  exact (canonical_flat Unit x y).trans ((and_congr (he x) (not_congr (he y))).trans (hf _ _).symm)

theorem two_canonical_iso (A : Reduct) (ho : Two A) (hc : OneReceiver A) (hf : Flat A) :
    Isomorphic (canonical Bool) A := by
  classical
  obtain ⟨a,b,ha,hb,hab,hu⟩ := ho
  obtain ⟨c,hc,hv⟩ := hc
  let e : Domain Bool Unit → A.D := fun x => match x with
    | Sum.inl false => a
    | Sum.inl true => b
    | Sum.inr _ => c
  have hi : Function.Injective e := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        cases x <;> cases y
        · rfl
        · exact False.elim (hab h)
        · exact False.elim (hab h.symm)
        · rfl
      | inr y =>
        cases x
        · change a = c at h; exact False.elim (hc (h ▸ ha))
        · change b = c at h; exact False.elim (hc (h ▸ hb))
    | inr x =>
      cases y with
      | inl y =>
        cases y
        · change c = a at h; exact False.elim (hc (h.symm ▸ ha))
        · change c = b at h; exact False.elim (hc (h.symm ▸ hb))
      | inr y => cases x; cases y; rfl
  have hs : Function.Surjective e := by
    intro x
    by_cases hx : A.E x
    · rcases hu x hx with h | h
      · exact ⟨Sum.inl false,h.symm⟩
      · exact ⟨Sum.inl true,h.symm⟩
    · exact ⟨Sum.inr (), (hv x hx).symm⟩
  have he : ∀ x, (canonical Bool).E x ↔ A.E (e x) := by
    intro x
    cases x with
    | inl x => cases x <;> simp [canonical,esse,e,ha,hb]
    | inr x => simp [canonical,esse,e,hc]
  refine ⟨Equiv.ofBijective e ⟨hi,hs⟩,he,?_⟩
  intro x y
  change (canonical Bool).R x y ↔ A.R (e x) (e y)
  exact (canonical_flat Bool x y).trans ((and_congr (he x) (not_congr (he y))).trans (hf _ _).symm)

theorem one_categorical : Categorical TOne := by
  intro A C ha hc
  obtain ⟨h₁,h₂,h₃⟩ := (one_models_iff A).mp ha
  obtain ⟨k₁,k₂,k₃⟩ := (one_models_iff C).mp hc
  exact iso_trans (iso_symm (one_canonical_iso A h₁ h₂ h₃)) (one_canonical_iso C k₁ k₂ k₃)

theorem two_categorical : Categorical TTwo := by
  intro A C ha hc
  obtain ⟨h₁,h₂,h₃⟩ := (two_models_iff A).mp ha
  obtain ⟨k₁,k₂,k₃⟩ := (two_models_iff C).mp hc
  exact iso_trans (iso_symm (two_canonical_iso A h₁ h₂ h₃)) (two_canonical_iso C k₁ k₂ k₃)

theorem categorical_both_counts :
    (Satisfiable TOne ∧ Categorical TOne ∧ ∀ A, Models TOne A → One A) ∧
    (Satisfiable TTwo ∧ Categorical TTwo ∧ ∀ A, Models TTwo A → ¬ One A) := by
  exact ⟨⟨⟨canonical Unit,canonical_one_model⟩,one_categorical,fun A h => ((one_models_iff A).mp h).1⟩,
    ⟨⟨canonical Bool,canonical_two_model⟩,two_categorical,fun A h => two_not_one ((two_models_iff A).mp h).1⟩⟩

-- Both categorical theories have canonical models satisfying the preceding
-- relational OIT realization; this does not axiomatize all its meta-level conditions in FOL.
theorem categorical_oit_examples :
    (Categorical TOne ∧ Models TOne (canonical Unit) ∧ RelationalRealization (deep Unit (@emptyRel Unit)) (@esse Unit Unit)) ∧
    (Categorical TTwo ∧ Models TTwo (canonical Bool) ∧ RelationalRealization (deep Bool (@emptyRel Unit)) (@esse Bool Unit)) := by
  have hw : WellFounded (@emptyRel Unit) := ⟨fun x => Acc.intro x (fun _ h => False.elim h)⟩
  exact ⟨⟨one_categorical,canonical_one_model,UnifiedMetaphysicsPhase12.single_relational _ () (fun _ h => h)
    (fun _ _ _ h _ => False.elim h) hw⟩,
    ⟨two_categorical,canonical_two_model,UnifiedMetaphysicsPhase12.twin_relational _ () (fun _ h => h)
    (fun _ _ _ h _ => False.elim h) hw⟩⟩

-- Fixed arbitrary derived relation: full FOL can detect the root count,
-- even when equality-free sentences cannot distinguish the two reducts.
abbrev observed (X : Type) {Y : Type} (S : Y → Y → Prop) (b : Y) : Reduct where
  D := Domain X Y
  inhabited := ⟨Sum.inr b⟩
  E := esse
  R := edge S

theorem observed_single_one {Y : Type} (S : Y → Y → Prop) (b : Y) : One (observed Unit S b) :=
  UnifiedMetaphysicsPhase10.single_unique S

theorem observed_twin_not_one {Y : Type} (S : Y → Y → Prop) (b : Y) : ¬ One (observed Bool S b) :=
  UnifiedMetaphysicsPhase10.twin_not_unique S

theorem observed_eqFree_equivalent {Y : Type} (S : Y → Y → Prop) (b : Y) :
    EqFreeElemEq (observed Bool S b) (observed Unit S b) := by
  intro f hf he
  let ρ : Nat → Domain Bool Y := fun _ => Sum.inl false
  have ht := clone_formula_transfer (fun _ : Bool => ()) (fun z => ⟨false,by cases z; rfl⟩) S f he ρ
  constructor
  · intro h σ
    exact (sentence_agree (observed Unit S b) f hf _ σ).mp (ht.mp (h ρ))
  · intro h σ
    exact (sentence_agree (observed Bool S b) f hf ρ σ).mp (ht.mpr (h _))

theorem observed_not_elemEq {Y : Type} (S : Y → Y → Prop) (b : Y) :
    ¬ ElemEq (observed Unit S b) (observed Bool S b) :=
  differing_one_not_elemEq (observed_single_one S b) (observed_twin_not_one S b)

theorem fixed_derived_elementary_gap {Y : Type} (S : Y → Y → Prop) (b : Y)
    (hi : ∀ y, ¬ S y y) (ht : ∀ u v w, S u v → S v w → S u w) (hw : WellFounded S) :
    RelationalRealization (deep Unit S) (@esse Unit Y) ∧ RelationalRealization (deep Bool S) (@esse Bool Y) ∧
    ExactDerived (deep Unit S) (@esse Unit Y) S ∧ ExactDerived (deep Bool S) (@esse Bool Y) S ∧
    EqFreeElemEq (observed Bool S b) (observed Unit S b) ∧ ¬ ElemEq (observed Unit S b) (observed Bool S b) := by
  exact ⟨UnifiedMetaphysicsPhase12.single_relational S b hi ht hw,UnifiedMetaphysicsPhase12.twin_relational S b hi ht hw,
    UnifiedMetaphysicsPhase10.exact_derived S Unit,UnifiedMetaphysicsPhase10.exact_derived S Bool,
    observed_eqFree_equivalent S b,observed_not_elemEq S b⟩

-- The common two-sentence theory does not select a root count. Adding
-- oneF or twoF selects a categorical extension; categoricity alone
-- supplies neither added sentence.
def TCommon : Theory := fun f => f = receiverF ∨ f = flatF

theorem common_single_model : Models TCommon (canonical Unit) := by
  intro f hf
  rcases hf with h | h
  · rw [h]; exact (receiver_sat _).mpr (canonical_receiver Unit)
  · rw [h]; exact (flat_sat _).mpr (canonical_flat Unit)

theorem common_twin_model : Models TCommon (canonical Bool) := by
  intro f hf
  rcases hf with h | h
  · rw [h]; exact (receiver_sat _).mpr (canonical_receiver Bool)
  · rw [h]; exact (flat_sat _).mpr (canonical_flat Bool)

theorem common_not_categorical : ¬ Categorical TCommon :=
  varying_theory_not_categorical _ _ common_single_model common_twin_model canonical_one (two_not_one canonical_two)

theorem common_not_complete : ¬ SemComplete TCommon :=
  varying_theory_not_complete _ _ common_single_model common_twin_model canonical_one (two_not_one canonical_two)

theorem equality_free_theory_transfer {T : Theory} (A C : Reduct)
    (he : EqFreeElemEq A C) (ht : ∀ f, T f → Scoped 0 f ∧ EqFree f) :
    Models T A ↔ Models T C := by
  constructor
  · intro h f hf; exact (he f (ht f hf).1 (ht f hf).2).mp (h f hf)
  · intro h f hf; exact (he f (ht f hf).1 (ht f hf).2).mpr (h f hf)

theorem equality_free_theory_cannot_select_single {T : Theory} {Y : Type} (S : Y → Y → Prop) (b : Y)
    (ht : ∀ f, T f → Scoped 0 f ∧ EqFree f) (h : Models T (observed Unit S b)) :
    Models T (observed Bool S b) ∧ ¬ One (observed Bool S b) :=
  ⟨(equality_free_theory_transfer _ _ (observed_eqFree_equivalent S b) ht).mpr h,observed_twin_not_one S b⟩

end OIT.UnifiedMetaphysicsPhase17

#print axioms OIT.UnifiedMetaphysicsPhase17.iso_refl
#print axioms OIT.UnifiedMetaphysicsPhase17.iso_symm
#print axioms OIT.UnifiedMetaphysicsPhase17.iso_trans
#print axioms OIT.UnifiedMetaphysicsPhase17.iso_one
#print axioms OIT.UnifiedMetaphysicsPhase17.iso_formula_transfer
#print axioms OIT.UnifiedMetaphysicsPhase17.sentence_agree
#print axioms OIT.UnifiedMetaphysicsPhase17.iso_elemEq
#print axioms OIT.UnifiedMetaphysicsPhase17.categorical_complete
#print axioms OIT.UnifiedMetaphysicsPhase17.categorical_fixes_one
#print axioms OIT.UnifiedMetaphysicsPhase17.eval_neg
#print axioms OIT.UnifiedMetaphysicsPhase17.eval_and
#print axioms OIT.UnifiedMetaphysicsPhase17.eval_or
#print axioms OIT.UnifiedMetaphysicsPhase17.eval_exists
#print axioms OIT.UnifiedMetaphysicsPhase17.eval_iff
#print axioms OIT.UnifiedMetaphysicsPhase17.one_scoped
#print axioms OIT.UnifiedMetaphysicsPhase17.two_scoped
#print axioms OIT.UnifiedMetaphysicsPhase17.receiver_scoped
#print axioms OIT.UnifiedMetaphysicsPhase17.flat_scoped
#print axioms OIT.UnifiedMetaphysicsPhase17.one_eval
#print axioms OIT.UnifiedMetaphysicsPhase17.two_eval
#print axioms OIT.UnifiedMetaphysicsPhase17.receiver_eval
#print axioms OIT.UnifiedMetaphysicsPhase17.flat_eval
#print axioms OIT.UnifiedMetaphysicsPhase17.sat_iff_of_eval
#print axioms OIT.UnifiedMetaphysicsPhase17.one_sat
#print axioms OIT.UnifiedMetaphysicsPhase17.two_sat
#print axioms OIT.UnifiedMetaphysicsPhase17.receiver_sat
#print axioms OIT.UnifiedMetaphysicsPhase17.flat_sat
#print axioms OIT.UnifiedMetaphysicsPhase17.elemEq_one
#print axioms OIT.UnifiedMetaphysicsPhase17.two_not_one
#print axioms OIT.UnifiedMetaphysicsPhase17.differing_one_not_elemEq
#print axioms OIT.UnifiedMetaphysicsPhase17.varying_theory_not_complete
#print axioms OIT.UnifiedMetaphysicsPhase17.varying_theory_not_categorical
#print axioms OIT.UnifiedMetaphysicsPhase17.sat_neg_iff
#print axioms OIT.UnifiedMetaphysicsPhase17.fullTheory_models_iff
#print axioms OIT.UnifiedMetaphysicsPhase17.fullTheory_complete
#print axioms OIT.UnifiedMetaphysicsPhase17.one_models_iff
#print axioms OIT.UnifiedMetaphysicsPhase17.two_models_iff
#print axioms OIT.UnifiedMetaphysicsPhase17.canonical_receiver
#print axioms OIT.UnifiedMetaphysicsPhase17.canonical_flat
#print axioms OIT.UnifiedMetaphysicsPhase17.canonical_one
#print axioms OIT.UnifiedMetaphysicsPhase17.canonical_two
#print axioms OIT.UnifiedMetaphysicsPhase17.canonical_one_model
#print axioms OIT.UnifiedMetaphysicsPhase17.canonical_two_model
#print axioms OIT.UnifiedMetaphysicsPhase17.one_canonical_iso
#print axioms OIT.UnifiedMetaphysicsPhase17.two_canonical_iso
#print axioms OIT.UnifiedMetaphysicsPhase17.one_categorical
#print axioms OIT.UnifiedMetaphysicsPhase17.two_categorical
#print axioms OIT.UnifiedMetaphysicsPhase17.categorical_both_counts
#print axioms OIT.UnifiedMetaphysicsPhase17.categorical_oit_examples
#print axioms OIT.UnifiedMetaphysicsPhase17.observed_single_one
#print axioms OIT.UnifiedMetaphysicsPhase17.observed_twin_not_one
#print axioms OIT.UnifiedMetaphysicsPhase17.observed_eqFree_equivalent
#print axioms OIT.UnifiedMetaphysicsPhase17.observed_not_elemEq
#print axioms OIT.UnifiedMetaphysicsPhase17.fixed_derived_elementary_gap
#print axioms OIT.UnifiedMetaphysicsPhase17.common_single_model
#print axioms OIT.UnifiedMetaphysicsPhase17.common_twin_model
#print axioms OIT.UnifiedMetaphysicsPhase17.common_not_categorical
#print axioms OIT.UnifiedMetaphysicsPhase17.common_not_complete
#print axioms OIT.UnifiedMetaphysicsPhase17.equality_free_theory_transfer
#print axioms OIT.UnifiedMetaphysicsPhase17.equality_free_theory_cannot_select_single
#eval Lean.versionString

/- Phase XVIII: root counting, finite fragments and compactness boundaries.
   General compactness is an explicit hypothesis, not an added axiom.
   The concrete root-count and chain-fragment examples are unconditional.
   Open formulas with a shared assignment represent fresh constants. -/
namespace OIT.UnifiedMetaphysicsPhase18
open OIT
open OIT.DyadicV4 (push)
open OIT.StructuralIndiscernibilityAudit (SEval Scoped)
open OIT.UnifiedMetaphysicsPhase17

-- Actual finite FOL sentences, not a cardinality predicate in the signature.
def topF : Form := negF .bot
def freshF (j : Nat) : Nat → Form
  | 0 => topF
  | k+1 => andF (freshF j k) (negF (.equal k j))
def blockF : Nat → Form
  | 0 => topF
  | n+1 => andF (blockF n) (andF (.unary () n) (freshF n n))
def closeF : Nat → Form → Form
  | 0,f => f
  | n+1,f => exF (closeF n f)
def countF (n : Nat) : Form := closeF n (blockF n)

def Prefix (A : Reduct) (ρ : Nat → A.D) (n : Nat) : Prop :=
  (∀ i, i < n → A.E (ρ i)) ∧ (∀ i j, i < j → j < n → ρ i ≠ ρ j)
def AtLeast (A : Reduct) (n : Nat) : Prop := ∃ ρ, Prefix A ρ n
def Unbounded (A : Reduct) : Prop := ∀ n, AtLeast A n
def FiniteBound (A : Reduct) : Prop := ∃ n, ¬ AtLeast A n

theorem top_eval (A : Reduct) (ρ : Nat → A.D) : SEval (U A) (B A) ρ topF := by
  intro h; exact h

theorem fresh_eval (A : Reduct) (ρ : Nat → A.D) (j k : Nat) :
    SEval (U A) (B A) ρ (freshF j k) ↔ ∀ i, i < k → ρ i ≠ ρ j := by
  induction k with
  | zero => exact ⟨fun _ i hi => False.elim (Nat.not_lt_zero i hi),fun _ => top_eval A ρ⟩
  | succ k ih =>
    rw [freshF,eval_and,ih]
    change ((∀ i, i < k → ρ i ≠ ρ j) ∧ ρ k ≠ ρ j) ↔ _
    constructor
    · rintro ⟨h,hk⟩ i hi
      by_cases he : i = k
      · subst i; exact hk
      · exact h i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega),h k (by omega)⟩

theorem block_eval (A : Reduct) (ρ : Nat → A.D) (n : Nat) :
    SEval (U A) (B A) ρ (blockF n) ↔ Prefix A ρ n := by
  induction n with
  | zero =>
    exact ⟨fun _ => ⟨fun i hi => False.elim (Nat.not_lt_zero i hi),
      fun i j _ hj => False.elim (Nat.not_lt_zero j hj)⟩,fun _ => top_eval A ρ⟩
  | succ n ih =>
    rw [blockF,eval_and,ih,eval_and,fresh_eval]
    change (Prefix A ρ n ∧ A.E (ρ n) ∧ (∀ i, i < n → ρ i ≠ ρ n)) ↔ Prefix A ρ (n+1)
    constructor
    · rintro ⟨⟨he,hd⟩,hn,hf⟩
      constructor
      · intro i hi
        by_cases h : i = n
        · subst i; exact hn
        · exact he i (by omega)
      · intro i j hij hj
        by_cases h : j = n
        · subst j; exact hf i hij
        · exact hd i j hij (by omega)
    · rintro ⟨he,hd⟩
      exact ⟨⟨fun i hi => he i (by omega),fun i j hij hj => hd i j hij (by omega)⟩,
        he n (by omega),fun i hi => hd i n hi (by omega)⟩

theorem scoped_mono (f : Form) (k l : Nat) (hkl : k ≤ l) (h : Scoped k f) : Scoped l f := by
  induction f generalizing k l with
  | unary u i => exact Nat.lt_of_lt_of_le h hkl
  | binary b i j => exact ⟨Nat.lt_of_lt_of_le h.1 hkl,Nat.lt_of_lt_of_le h.2 hkl⟩
  | equal i j => exact ⟨Nat.lt_of_lt_of_le h.1 hkl,Nat.lt_of_lt_of_le h.2 hkl⟩
  | bot => exact True.intro
  | imp f g ihf ihg => exact ⟨ihf k l hkl h.1,ihg k l hkl h.2⟩
  | all f ih => exact ih (k+1) (l+1) (by omega) h

theorem scoped_and (f g : Form) (k : Nat) (hf : Scoped k f) (hg : Scoped k g) :
    Scoped k (andF f g) := ⟨⟨hf,⟨hg,True.intro⟩⟩,True.intro⟩

theorem fresh_scoped (j k l : Nat) (hj : j < l) (hk : k ≤ l) : Scoped l (freshF j k) := by
  induction k with
  | zero => exact ⟨True.intro,True.intro⟩
  | succ k ih =>
    apply scoped_and
    · exact ih (by omega)
    · exact ⟨⟨by omega,hj⟩,True.intro⟩

theorem block_scoped (n : Nat) : Scoped n (blockF n) := by
  induction n with
  | zero => exact ⟨True.intro,True.intro⟩
  | succ n ih =>
    apply scoped_and
    · exact scoped_mono _ n (n+1) (by omega) ih
    · exact scoped_and _ _ _ (by change n < n+1; omega) (fresh_scoped n n (n+1) (by omega) (by omega))

theorem close_scoped (n k : Nat) (f : Form) (h : Scoped (k+n) f) : Scoped k (closeF n f) := by
  induction n generalizing k with
  | zero => exact h
  | succ n ih =>
    change (Scoped (k+1) (closeF n f) ∧ True) ∧ True
    have hh : k+1+n = k+(n+1) := by omega
    exact ⟨⟨ih (k+1) (by rw [hh]; exact h),True.intro⟩,True.intro⟩

theorem count_scoped (n : Nat) : Scoped 0 (countF n) :=
  close_scoped n 0 _ (by simpa using block_scoped n)

-- Quantifier closure realizes any assignment prefix and preserves the tail.
theorem close_eval (A : Reduct) (n : Nat) (f : Form) (ρ : Nat → A.D) :
    SEval (U A) (B A) ρ (closeF n f) ↔
      ∃ σ : Nat → A.D, (∀ i, σ (i+n) = ρ i) ∧ SEval (U A) (B A) σ f := by
  induction n generalizing ρ with
  | zero =>
    constructor
    · intro h; exact ⟨ρ,fun _ => rfl,h⟩
    · rintro ⟨σ,hσ,hf⟩
      have he : σ = ρ := funext (fun i => hσ i)
      exact he ▸ hf
  | succ n ih =>
    rw [closeF,eval_exists]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨σ,hσ,hf⟩ := (ih (push x ρ)).mp hx
      refine ⟨σ,?_,hf⟩
      intro i
      have ht := hσ (i+1)
      rw [show i+(n+1) = (i+1)+n by omega]
      exact ht
    · rintro ⟨σ,hσ,hf⟩
      refine ⟨σ n,(ih (push (σ n) ρ)).mpr ⟨σ,?_,hf⟩⟩
      intro i
      cases i with
      | zero => simp [push]
      | succ i =>
        rw [show (i+1)+n = i+(n+1) by omega]
        exact hσ i

theorem count_eval (A : Reduct) (ρ : Nat → A.D) (n : Nat) :
    SEval (U A) (B A) ρ (countF n) ↔ AtLeast A n := by
  rw [countF,close_eval]
  constructor
  · rintro ⟨σ,_,hf⟩; exact ⟨σ,(block_eval A σ n).mp hf⟩
  · rintro ⟨τ,ht⟩
    let σ : Nat → A.D := fun i => if i < n then τ i else ρ (i-n)
    refine ⟨σ,?_,(block_eval A σ n).mpr ?_⟩
    · intro i
      simp [σ,show ¬ i+n < n by omega]
    · constructor
      · intro i hi; simpa [σ,hi] using ht.1 i hi
      · intro i j hij hj
        have hi : i < n := by omega
        simpa [σ,hi,hj] using ht.2 i j hij hj

theorem count_sat (A : Reduct) (n : Nat) : Sat A (countF n) ↔ AtLeast A n :=
  sat_iff_of_eval A _ _ (fun ρ => count_eval A ρ n)

theorem count_zero (A : Reduct) : AtLeast A 0 := by
  obtain ⟨a⟩ := A.inhabited
  exact ⟨fun _ => a,fun i hi => False.elim (Nat.not_lt_zero i hi),
    fun i j _ hj => False.elim (Nat.not_lt_zero j hj)⟩

theorem count_mono (A : Reduct) {n m : Nat} (h : n ≤ m) (hm : AtLeast A m) : AtLeast A n := by
  obtain ⟨ρ,he,hd⟩ := hm
  exact ⟨ρ,fun i hi => he i (by omega),fun i j hij hj => hd i j hij (by omega)⟩

theorem count_embedding (A : Reduct) (n : Nat) : AtLeast A n ↔
    ∃ e : Fin n → {x : A.D // A.E x}, Function.Injective e := by
  classical
  constructor
  · rintro ⟨ρ,he,hd⟩
    refine ⟨fun i => ⟨ρ i.val,he i.val i.isLt⟩,?_⟩
    intro i j hij
    have h : ρ i.val = ρ j.val := congrArg Subtype.val hij
    apply Fin.ext
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact hd i.val j.val hl j.isLt h
    · exact hd j.val i.val hl i.isLt h.symm
  · rintro ⟨e,hi⟩
    obtain ⟨a⟩ := A.inhabited
    let ρ : Nat → A.D := fun i => if h : i < n then (e ⟨i,h⟩).val else a
    refine ⟨ρ,?_,?_⟩
    · intro i hi'; simpa [ρ,hi'] using (e ⟨i,hi'⟩).property
    · intro i j hij hj h
      have hi' : i < n := by omega
      have hv : (e ⟨i,hi'⟩).val = (e ⟨j,hj⟩).val := by simpa [ρ,hi',hj] using h
      have he : (⟨i,hi'⟩ : Fin n) = ⟨j,hj⟩ := hi (Subtype.ext hv)
      have hh : i = j := congrArg Fin.val he
      exact (Nat.ne_of_lt hij) hh

theorem finite_has_bound (A : Reduct) (h : Finite {x : A.D // A.E x}) : FiniteBound A := by
  classical
  letI : Finite {x : A.D // A.E x} := h
  letI : Fintype {x : A.D // A.E x} := Fintype.ofFinite _
  refine ⟨Fintype.card {x : A.D // A.E x}+1,?_⟩
  intro hn
  obtain ⟨e,he⟩ := (count_embedding A _).mp hn
  have hc := Fintype.card_le_of_injective e he
  rw [Fintype.card_fin] at hc
  omega

theorem prefix_extend (A : Reduct) (ρ : Nat → A.D) (n : Nat) (hp : Prefix A ρ n)
    (x : A.D) (hx : A.E x) (hf : ∀ i, i < n → ρ i ≠ x) : AtLeast A (n+1) := by
  let σ : Nat → A.D := fun i => if i = n then x else ρ i
  refine ⟨σ,?_,?_⟩
  · intro i hi
    by_cases h : i = n
    · simp [σ,h,hx]
    · simpa [σ,h] using hp.1 i (by omega)
  · intro i j hij hj
    have hi : i ≠ n := by omega
    by_cases h : j = n
    · subst j
      simpa [σ,hi] using hf i hij
    · simpa [σ,hi,h] using hp.2 i j hij (by omega)

theorem missing_count_finite (A : Reduct) (n : Nat) (hn : ¬ AtLeast A n) :
    Finite {x : A.D // A.E x} := by
  classical
  induction n with
  | zero => exact False.elim (hn (count_zero A))
  | succ n ih =>
    by_cases hp : AtLeast A n
    · obtain ⟨ρ,hρ⟩ := hp
      let e : Fin n → {x : A.D // A.E x} := fun i => ⟨ρ i.val,hρ.1 i.val i.isLt⟩
      apply Finite.of_surjective e
      intro x
      have hex : ∃ i, i < n ∧ ρ i = x.val := by
        by_contra hh
        apply hn
        apply prefix_extend A ρ n hρ x.val x.property
        intro i hi he
        exact hh ⟨i,hi,he⟩
      obtain ⟨i,hi,he⟩ := hex
      exact ⟨⟨i,hi⟩,Subtype.ext he⟩
    · exact ih hp

theorem finite_bound_iff (A : Reduct) : FiniteBound A ↔ Finite {x : A.D // A.E x} := by
  constructor
  · rintro ⟨n,hn⟩; exact missing_count_finite A n hn
  · exact finite_has_bound A

theorem unbounded_not_finite (A : Reduct) (h : Unbounded A) : ¬ Finite {x : A.D // A.E x} := by
  intro hf
  obtain ⟨n,hn⟩ := finite_has_bound A hf
  exact hn (h n)

theorem bound_not_unbounded (A : Reduct) : FiniteBound A ↔ ¬ Unbounded A := by
  classical
  constructor
  · rintro ⟨n,hn⟩ hu; exact hn (hu n)
  · intro h
    by_contra hn
    apply h
    intro n
    by_contra hcount
    exact hn ⟨n,hcount⟩

theorem finite_count (n : Nat) : AtLeast (canonical (Fin n)) n := by
  apply (count_embedding _ _).mpr
  refine ⟨fun i => ⟨Sum.inl i,True.intro⟩,?_⟩
  intro i j h
  exact Sum.inl.inj (congrArg Subtype.val h)

theorem finite_canonical_bound (n : Nat) : FiniteBound (canonical (Fin n)) := by
  apply finite_has_bound
  let e : {x : (canonical (Fin n)).D // (canonical (Fin n)).E x} → Fin n := fun x =>
    match x with
    | ⟨Sum.inl i,_⟩ => i
    | ⟨Sum.inr _,h⟩ => False.elim h
  apply Finite.of_injective e
  intro x y h
  obtain ⟨x,hx⟩ := x
  obtain ⟨y,hy⟩ := y
  cases x with
  | inl i =>
    cases y with
    | inl j => exact Subtype.ext (congrArg Sum.inl h)
    | inr j => exact False.elim hy
  | inr i => exact False.elim hx

theorem nat_unbounded : Unbounded (canonical Nat) := by
  intro n
  refine ⟨fun i => Sum.inl i,fun _ _ => True.intro,?_⟩
  intro i j hij _hj h
  exact (Nat.ne_of_lt hij) (Sum.inl.inj h)

theorem common_canonical (X : Type) : Models TCommon (canonical X) := by
  intro f hf
  rcases hf with h | h
  · rw [h]; exact (receiver_sat _).mpr (canonical_receiver X)
  · rw [h]; exact (flat_sat _).mpr (canonical_flat X)

theorem common_arbitrary_finite : ∀ n, ∃ A, Models TCommon A ∧ AtLeast A n ∧ FiniteBound A :=
  fun n => ⟨canonical (Fin (n+1)),common_canonical _,count_mono _ (by omega) (finite_count (n+1)),finite_canonical_bound _⟩

theorem common_infinite : ∃ A, Models TCommon A ∧ Unbounded A ∧ ¬ Finite {x : A.D // A.E x} :=
  ⟨canonical Nat,common_canonical _,nat_unbounded,unbounded_not_finite _ nat_unbounded⟩

theorem finite_twin_not_one : Models TCommon (canonical Bool) ∧ FiniteBound (canonical Bool) ∧ ¬ One (canonical Bool) := by
  refine ⟨common_twin_model,finite_has_bound _ ?_,two_not_one canonical_two⟩
  let e : {x : (canonical Bool).D // (canonical Bool).E x} → Bool := fun x =>
    match x with
    | ⟨Sum.inl b,_⟩ => b
    | ⟨Sum.inr _,h⟩ => False.elim h
  apply Finite.of_injective e
  intro x y h
  obtain ⟨x,hx⟩ := x
  obtain ⟨y,hy⟩ := y
  cases x with
  | inl i =>
    cases y with
    | inl j => exact Subtype.ext (congrArg Sum.inl h)
    | inr j => exact False.elim hy
  | inr i => exact False.elim hx

-- Compactness statement for this exact sentence syntax. No new axiom.
def ClosedTheory (T : Theory) : Prop := ∀ f, T f → Scoped 0 f
def FiniteSat (T : Theory) : Prop :=
  ∀ L : List Form, (∀ f, f ∈ L → T f) → ∃ A : Reduct, ∀ f, f ∈ L → Sat A f
def SentenceCompactness : Prop := ∀ T : Theory, ClosedTheory T → FiniteSat T → Satisfiable T

def Counts (T : Theory) : Theory := fun f => T f ∨ ∃ n, f = countF n

theorem counts_closed {T : Theory} (h : ClosedTheory T) : ClosedTheory (Counts T) := by
  intro f hf
  rcases hf with hf | ⟨n,rfl⟩
  · exact h f hf
  · exact count_scoped n

theorem list_count_bound (T : Theory) (L : List Form) (h : ∀ f, f ∈ L → Counts T f) :
    ∃ N : Nat, ∀ f, f ∈ L → T f ∨ ∃ n, n ≤ N ∧ f = countF n := by
  induction L with
  | nil => exact ⟨0,fun f hf => False.elim (by simpa using hf)⟩
  | cons a L ih =>
    obtain ⟨N,hN⟩ := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    rcases h a (by simp) with ha | ⟨n,hn⟩
    · refine ⟨N,?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact Or.inl ha
      · exact hN f hf
    · refine ⟨max N n,?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact Or.inr ⟨n,le_max_right _ _,hn⟩
      · rcases hN f hf with ht | ⟨k,hk,he⟩
        · exact Or.inl ht
        · exact Or.inr ⟨k,le_trans hk (le_max_left _ _),he⟩

theorem counts_finitely_sat {T : Theory} (h : ∀ n, ∃ A, Models T A ∧ AtLeast A n) : FiniteSat (Counts T) := by
  intro L hL
  obtain ⟨N,hN⟩ := list_count_bound T L hL
  obtain ⟨A,hA,hc⟩ := h N
  refine ⟨A,?_⟩
  intro f hf
  rcases hN f hf with ht | ⟨n,hn,rfl⟩
  · exact hA f ht
  · exact (count_sat A n).mpr (count_mono A hn hc)

theorem counts_models_iff (T : Theory) (A : Reduct) : Models (Counts T) A ↔ Models T A ∧ Unbounded A := by
  constructor
  · intro h
    exact ⟨fun f hf => h f (Or.inl hf),fun n => (count_sat A n).mp (h _ (Or.inr ⟨n,rfl⟩))⟩
  · rintro ⟨ht,hu⟩ f (hf | ⟨n,rfl⟩)
    · exact ht f hf
    · exact (count_sat A n).mpr (hu n)

theorem compactness_unbounded (hc : SentenceCompactness) {T : Theory} (ht : ClosedTheory T)
    (h : ∀ n, ∃ A, Models T A ∧ AtLeast A n) : ∃ A, Models T A ∧ Unbounded A := by
  obtain ⟨A,hA⟩ := hc (Counts T) (counts_closed ht) (counts_finitely_sat h)
  exact ⟨A,(counts_models_iff T A).mp hA⟩

theorem compactness_uniform_bound (hc : SentenceCompactness) {T : Theory} (ht : ClosedTheory T)
    (hf : ∀ A, Models T A → FiniteBound A) : ∃ n, ∀ A, Models T A → ¬ AtLeast A n := by
  classical
  by_contra hn
  have h : ∀ n, ∃ A, Models T A ∧ AtLeast A n := by
    intro n
    by_contra hh
    apply hn
    refine ⟨n,?_⟩
    intro A ha hcount
    exact hh ⟨A,ha,hcount⟩
  obtain ⟨A,ha,hu⟩ := compactness_unbounded hc ht h
  exact (bound_not_unbounded A).mp (hf A ha) hu

theorem no_unbounded_finite_axiomatization (hc : SentenceCompactness) {T : Theory} (ht : ClosedTheory T)
    (h : ∀ n, ∃ A, Models T A ∧ AtLeast A n) : ¬ ∀ A, Models T A → FiniteBound A := by
  intro hf
  obtain ⟨A,ha,hu⟩ := compactness_unbounded hc ht h
  exact (bound_not_unbounded A).mp (hf A ha) hu

theorem common_counts_model : Models (Counts TCommon) (canonical Nat) :=
  (counts_models_iff _ _).mpr ⟨common_canonical Nat,nat_unbounded⟩

theorem common_finite_not_axiomatizable (hc : SentenceCompactness) :
    ¬ ∃ T : Theory, ClosedTheory T ∧ ∀ A : Reduct,
      Models T A ↔ Models TCommon A ∧ Finite {x : A.D // A.E x} := by
  rintro ⟨T,ht,he⟩
  refine no_unbounded_finite_axiomatization hc ht ?_ ?_
  · intro n
    obtain ⟨A,ha,hn,hb⟩ := common_arbitrary_finite n
    exact ⟨A,(he A).mpr ⟨ha,(finite_bound_iff A).mp hb⟩,hn⟩
  · intro A ha
    exact (finite_bound_iff A).mpr ((he A).mp ha).2

-- These models retain the same receiver and satisfy the stronger Phase XII
-- realization, not merely the two-sentence reduct TCommon.
theorem canonical_relational (X : Type) (a : X) :
    UnifiedMetaphysicsPhase12.RelationalRealization
      (UnifiedMetaphysicsPhase10.deep X (@emptyRel Unit)) (@UnifiedMetaphysicsPhase10.esse X Unit) := by
  have hw : WellFounded (@emptyRel Unit) := ⟨fun x => Acc.intro x (fun _ h => False.elim h)⟩
  apply (UnifiedMetaphysicsPhase12.relational_realization_iff _ _).mpr
  exact UnifiedMetaphysicsPhase11.family_strong (@emptyRel Unit) X a () (fun _ h => h)
    (fun _ _ _ h _ => False.elim h) hw

theorem strong_finite_and_infinite :
    (∀ n : Nat, UnifiedMetaphysicsPhase12.RelationalRealization
      (UnifiedMetaphysicsPhase10.deep (Fin (n+1)) (@emptyRel Unit))
      (@UnifiedMetaphysicsPhase10.esse (Fin (n+1)) Unit) ∧
      AtLeast (canonical (Fin (n+1))) n ∧ FiniteBound (canonical (Fin (n+1)))) ∧
    (UnifiedMetaphysicsPhase12.RelationalRealization
      (UnifiedMetaphysicsPhase10.deep Nat (@emptyRel Unit)) (@UnifiedMetaphysicsPhase10.esse Nat Unit) ∧
      Unbounded (canonical Nat)) := by
  exact ⟨fun n => ⟨canonical_relational (Fin (n+1)) ⟨0,by omega⟩,
    count_mono _ (by omega) (finite_count (n+1)),finite_canonical_bound _⟩,
    ⟨canonical_relational Nat 0,nat_unbounded⟩⟩

-- Descending chains: free variable i is interpreted as a named constant c_i.
-- A single shared assignment is essential. Separate witnesses for each
-- finite length do not suffice (the apex model of Phase VII).
def chainF (i : Nat) : Form := .binary () (i+1) i
def Descends (A : Reduct) : Prop := ∃ ρ : Nat → A.D, ∀ i, A.R (ρ (i+1)) (ρ i)
def ChainTo (T : Theory) : Theory := fun f => T f ∨ ∃ i, f = chainF i

def JointModels (T : Theory) (A : Reduct) (ρ : Nat → A.D) : Prop :=
  ∀ f, T f → SEval (U A) (B A) ρ f
def JointFiniteSat (T : Theory) : Prop :=
  ∀ L : List Form, (∀ f, f ∈ L → T f) →
    ∃ (A : Reduct) (ρ : Nat → A.D), ∀ f, f ∈ L → SEval (U A) (B A) ρ f
def ConstantCompactness : Prop := ∀ T : Theory, JointFiniteSat T → ∃ A ρ, JointModels T A ρ

theorem chain_eval (A : Reduct) (ρ : Nat → A.D) (i : Nat) :
    SEval (U A) (B A) ρ (chainF i) ↔ A.R (ρ (i+1)) (ρ i) := Iff.rfl

theorem joint_closed_models {T : Theory} (ht : ClosedTheory T) (A : Reduct) (ρ : Nat → A.D) :
    JointModels T A ρ ↔ Models T A := by
  constructor
  · intro h f hf σ
    exact (sentence_agree A f (ht f hf) ρ σ).mp (h f hf)
  · intro h f hf; exact h f hf ρ

theorem joint_chain_iff {T : Theory} (ht : ClosedTheory T) (A : Reduct) (ρ : Nat → A.D) :
    JointModels (ChainTo T) A ρ ↔ Models T A ∧ ∀ i, A.R (ρ (i+1)) (ρ i) := by
  constructor
  · intro h
    refine ⟨(joint_closed_models ht A ρ).mp (fun f hf => h f (Or.inl hf)),?_⟩
    intro i
    exact (chain_eval A ρ i).mp (h _ (Or.inr ⟨i,rfl⟩))
  · rintro ⟨hT,hR⟩ f (hf | ⟨i,rfl⟩)
    · exact hT f hf ρ
    · exact (chain_eval A ρ i).mpr (hR i)

theorem list_chain_bound (T : Theory) (L : List Form) (h : ∀ f, f ∈ L → ChainTo T f) :
    ∃ N : Nat, ∀ f, f ∈ L → T f ∨ ∃ i, i < N ∧ f = chainF i := by
  induction L with
  | nil => exact ⟨0,fun f hf => False.elim (by simpa using hf)⟩
  | cons a L ih =>
    obtain ⟨N,hN⟩ := ih (fun f hf => h f (List.mem_cons_of_mem _ hf))
    rcases h a (by simp) with ha | ⟨i,hi⟩
    · refine ⟨N,?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact Or.inl ha
      · exact hN f hf
    · refine ⟨max N (i+1),?_⟩
      intro f hf
      rcases List.mem_cons.mp hf with rfl | hf
      · exact Or.inr ⟨i,lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _),hi⟩
      · rcases hN f hf with ht | ⟨j,hj,he⟩
        · exact Or.inl ht
        · exact Or.inr ⟨j,lt_of_lt_of_le hj (le_max_left _ _),he⟩

theorem chain_finitely_sat {T : Theory}
    (h : ∀ N, ∃ (A : Reduct) (ρ : Nat → A.D), Models T A ∧ ∀ i, i < N → A.R (ρ (i+1)) (ρ i)) :
    JointFiniteSat (ChainTo T) := by
  intro L hL
  obtain ⟨N,hN⟩ := list_chain_bound T L hL
  obtain ⟨A,ρ,hA,hR⟩ := h N
  refine ⟨A,ρ,?_⟩
  intro f hf
  rcases hN f hf with ht | ⟨i,hi,rfl⟩
  · exact hA f ht ρ
  · exact (chain_eval A ρ i).mpr (hR i hi)

theorem compactness_descending (hc : ConstantCompactness) {T : Theory} (ht : ClosedTheory T)
    (h : ∀ N, ∃ (A : Reduct) (ρ : Nat → A.D), Models T A ∧ ∀ i, i < N → A.R (ρ (i+1)) (ρ i)) :
    ∃ A, Models T A ∧ Descends A := by
  obtain ⟨A,ρ,hA⟩ := hc _ (chain_finitely_sat h)
  obtain ⟨hm,hr⟩ := (joint_chain_iff ht A ρ).mp hA
  exact ⟨A,hm,ρ,hr⟩

theorem wf_excludes_descent (A : Reduct) (hw : WellFounded A.R) : ¬ Descends A := by
  rintro ⟨ρ,hρ⟩
  have hf : ∀ x, ∀ i, ρ i = x → False := by
    intro x
    refine hw.induction (C := fun x => ∀ i, ρ i = x → False) x ?_
    intro y ih i hi
    have hr : A.R (ρ (i+1)) y := by rw [← hi]; exact hρ i
    exact ih _ hr (i+1) rfl
  exact hf (ρ 0) 0 rfl

theorem compactness_uniform_depth (hc : ConstantCompactness) {T : Theory} (ht : ClosedTheory T)
    (hw : ∀ A, Models T A → WellFounded A.R) :
    ∃ N, ∀ (A : Reduct) (ρ : Nat → A.D), Models T A → ¬ (∀ i, i < N → A.R (ρ (i+1)) (ρ i)) := by
  classical
  by_contra hn
  have hh : ∀ N, ∃ (A : Reduct) (ρ : Nat → A.D), Models T A ∧ ∀ i, i < N → A.R (ρ (i+1)) (ρ i) := by
    intro N
    by_contra hh
    apply hn
    refine ⟨N,?_⟩
    intro A ρ ha hr
    exact hh ⟨A,ρ,ha,hr⟩
  obtain ⟨A,ha,hd⟩ := compactness_descending hc ht hh
  exact wf_excludes_descent A (hw A ha) hd

-- Concrete finite-fragment models for chains: Nat with its well-founded <.
def natOrder : Reduct where
  D := Nat
  inhabited := ⟨0⟩
  E := fun x => x = 0
  R := (· < ·)
def intOrder : Reduct where
  D := Int
  inhabited := ⟨0⟩
  E := fun x => x = 0
  R := (· < ·)

theorem natOrder_wf : WellFounded natOrder.R := Nat.lt_wfRel.wf

theorem natOrder_prefix (N : Nat) : ∃ ρ : Nat → natOrder.D, ∀ i, i < N → natOrder.R (ρ (i+1)) (ρ i) := by
  refine ⟨fun i => N-i,?_⟩
  intro i hi
  change N-(i+1) < N-i
  omega

theorem intOrder_descends : Descends intOrder := by
  refine ⟨fun i => -(Int.ofNat i),?_⟩
  intro i
  change -(↑(i+1) : Int) < -(↑i : Int)
  apply neg_lt_neg
  exact_mod_cast (Nat.lt_succ_self i)

theorem chain_empty_finitely_sat : JointFiniteSat (ChainTo (fun _ => False)) := by
  apply chain_finitely_sat
  intro N
  obtain ⟨ρ,hρ⟩ := natOrder_prefix N
  exact ⟨natOrder,ρ,fun _ h => False.elim h,hρ⟩

theorem chain_empty_satisfiable : ∃ A ρ, JointModels (ChainTo (fun _ => False)) A ρ := by
  obtain ⟨ρ,hρ⟩ := intOrder_descends
  exact ⟨intOrder,ρ,(joint_chain_iff (fun _ h => False.elim h) _ _).mpr ⟨fun _ h => False.elim h,hρ⟩⟩

theorem wf_not_axiomatizable (hc : ConstantCompactness) :
    ¬ ∃ T : Theory, ClosedTheory T ∧ ∀ A : Reduct, Models T A ↔ WellFounded A.R := by
  rintro ⟨T,ht,he⟩
  obtain ⟨N,hN⟩ := compactness_uniform_depth hc ht (fun A h => (he A).mp h)
  obtain ⟨ρ,hρ⟩ := natOrder_prefix N
  exact hN natOrder ρ ((he natOrder).mpr natOrder_wf) hρ

end OIT.UnifiedMetaphysicsPhase18

#print axioms OIT.UnifiedMetaphysicsPhase18.top_eval
#print axioms OIT.UnifiedMetaphysicsPhase18.fresh_eval
#print axioms OIT.UnifiedMetaphysicsPhase18.block_eval
#print axioms OIT.UnifiedMetaphysicsPhase18.scoped_mono
#print axioms OIT.UnifiedMetaphysicsPhase18.scoped_and
#print axioms OIT.UnifiedMetaphysicsPhase18.fresh_scoped
#print axioms OIT.UnifiedMetaphysicsPhase18.block_scoped
#print axioms OIT.UnifiedMetaphysicsPhase18.close_scoped
#print axioms OIT.UnifiedMetaphysicsPhase18.count_scoped
#print axioms OIT.UnifiedMetaphysicsPhase18.close_eval
#print axioms OIT.UnifiedMetaphysicsPhase18.count_eval
#print axioms OIT.UnifiedMetaphysicsPhase18.count_sat
#print axioms OIT.UnifiedMetaphysicsPhase18.count_zero
#print axioms OIT.UnifiedMetaphysicsPhase18.count_mono
#print axioms OIT.UnifiedMetaphysicsPhase18.count_embedding
#print axioms OIT.UnifiedMetaphysicsPhase18.finite_has_bound
#print axioms OIT.UnifiedMetaphysicsPhase18.prefix_extend
#print axioms OIT.UnifiedMetaphysicsPhase18.missing_count_finite
#print axioms OIT.UnifiedMetaphysicsPhase18.finite_bound_iff
#print axioms OIT.UnifiedMetaphysicsPhase18.unbounded_not_finite
#print axioms OIT.UnifiedMetaphysicsPhase18.bound_not_unbounded
#print axioms OIT.UnifiedMetaphysicsPhase18.finite_count
#print axioms OIT.UnifiedMetaphysicsPhase18.finite_canonical_bound
#print axioms OIT.UnifiedMetaphysicsPhase18.nat_unbounded
#print axioms OIT.UnifiedMetaphysicsPhase18.common_canonical
#print axioms OIT.UnifiedMetaphysicsPhase18.common_arbitrary_finite
#print axioms OIT.UnifiedMetaphysicsPhase18.common_infinite
#print axioms OIT.UnifiedMetaphysicsPhase18.finite_twin_not_one
#print axioms OIT.UnifiedMetaphysicsPhase18.counts_closed
#print axioms OIT.UnifiedMetaphysicsPhase18.list_count_bound
#print axioms OIT.UnifiedMetaphysicsPhase18.counts_finitely_sat
#print axioms OIT.UnifiedMetaphysicsPhase18.counts_models_iff
#print axioms OIT.UnifiedMetaphysicsPhase18.compactness_unbounded
#print axioms OIT.UnifiedMetaphysicsPhase18.compactness_uniform_bound
#print axioms OIT.UnifiedMetaphysicsPhase18.no_unbounded_finite_axiomatization
#print axioms OIT.UnifiedMetaphysicsPhase18.common_counts_model
#print axioms OIT.UnifiedMetaphysicsPhase18.common_finite_not_axiomatizable
#print axioms OIT.UnifiedMetaphysicsPhase18.canonical_relational
#print axioms OIT.UnifiedMetaphysicsPhase18.strong_finite_and_infinite
#print axioms OIT.UnifiedMetaphysicsPhase18.chain_eval
#print axioms OIT.UnifiedMetaphysicsPhase18.joint_closed_models
#print axioms OIT.UnifiedMetaphysicsPhase18.joint_chain_iff
#print axioms OIT.UnifiedMetaphysicsPhase18.list_chain_bound
#print axioms OIT.UnifiedMetaphysicsPhase18.chain_finitely_sat
#print axioms OIT.UnifiedMetaphysicsPhase18.compactness_descending
#print axioms OIT.UnifiedMetaphysicsPhase18.wf_excludes_descent
#print axioms OIT.UnifiedMetaphysicsPhase18.compactness_uniform_depth
#print axioms OIT.UnifiedMetaphysicsPhase18.natOrder_wf
#print axioms OIT.UnifiedMetaphysicsPhase18.natOrder_prefix
#print axioms OIT.UnifiedMetaphysicsPhase18.intOrder_descends
#print axioms OIT.UnifiedMetaphysicsPhase18.chain_empty_finitely_sat
#print axioms OIT.UnifiedMetaphysicsPhase18.chain_empty_satisfiable
#print axioms OIT.UnifiedMetaphysicsPhase18.wf_not_axiomatizable
#eval Lean.versionString

/- Phase XIX: transport Mathlib's semantic compactness theorem into the
   Phase XVII/XVIII syntax. The auxiliary language has E, R and countably
   many nullary function symbols for free-variable assignments. No new
   object-language metaphysical premises are added. -/
namespace OIT.UnifiedMetaphysicsPhase19
open OIT.DyadicV4 (push)
open OIT.StructuralIndiscernibilityAudit (SEval)
open OIT.UnifiedMetaphysicsPhase17
open OIT.UnifiedMetaphysicsPhase18
open FirstOrder

inductive CSymbol : Nat → Type
  | name : Nat → CSymbol 0
inductive RSymbol : Nat → Type
  | esse : RSymbol 1
  | dep : RSymbol 2

abbrev lang : FirstOrder.Language.{0,0} := ⟨CSymbol, RSymbol⟩

abbrev BForm (n : Nat) := lang.BoundedFormula Empty n
abbrev TTerm (n : Nat) := lang.Term (Empty ⊕ Fin n)

-- Explicit indexed eliminators avoid dependent-match syntax and
-- keep the interpretation definitionally reducible.
abbrev interpretFun (A : Reduct) (ρ : Nat → A.D) :
    {n : Nat} → CSymbol n → (Fin n → A.D) → A.D
  | _, .name i => fun _ => ρ i

abbrev interpretRel (A : Reduct) :
    {n : Nat} → RSymbol n → (Fin n → A.D) → Prop
  | _, .esse => fun xs => A.E (xs 0)
  | _, .dep => fun xs => A.R (xs 0) (xs 1)

abbrev mkStructure (A : Reduct) (ρ : Nat → A.D) : lang.Structure A.D where
  funMap := fun {n} c => @interpretFun A ρ n c
  RelMap := fun {n} r => @interpretRel A n r

abbrev readReduct (M : Type) [s : lang.Structure M] [Nonempty M] : Reduct where
  D := M
  inhabited := inferInstance
  E := fun x => s.RelMap RSymbol.esse (fun _ => x)
  R := fun x y => s.RelMap RSymbol.dep ![x,y]

abbrev readNames (M : Type) [s : lang.Structure M] : Nat → M :=
  fun i => s.funMap (CSymbol.name i) Fin.elim0

def toTerm {n : Nat} : Nat ⊕ Fin n → TTerm n
  | .inl i => .func (CSymbol.name i) Fin.elim0
  | .inr j => .var (.inr j)

def extend {n : Nat} (r : Nat → Nat ⊕ Fin n) : Nat → Nat ⊕ Fin (n+1) :=
  push (.inr (Fin.last n)) (fun i => Sum.map id Fin.castSucc (r i))

def translate : (f : Form) → (n : Nat) → (Nat → Nat ⊕ Fin n) → BForm n
  | .unary _ i, _, r => .rel RSymbol.esse (fun _ => toTerm (r i))
  | .binary _ i j, _, r => .rel RSymbol.dep ![toTerm (r i), toTerm (r j)]
  | .equal i j, _, r => .equal (toTerm (r i)) (toTerm (r j))
  | .bot, _, _ => .falsum
  | .imp f g, n, r => .imp (translate f n r) (translate g n r)
  | .all f, n, r => .all (translate f (n+1) (extend r))

def sentence (f : Form) : lang.Sentence := translate f 0 Sum.inl

def assign {M : Type} {n : Nat} (ρ : Nat → M) (xs : Fin n → M)
    (r : Nat → Nat ⊕ Fin n) : Nat → M := fun i => Sum.elim ρ xs (r i)

theorem assign_extend {M : Type} {n : Nat} (ρ : Nat → M) (xs : Fin n → M)
    (r : Nat → Nat ⊕ Fin n) (x : M) :
    assign ρ (Fin.snoc xs x) (extend r) = push x (assign ρ xs r) := by
  funext i
  cases i with
  | zero => simp [assign, extend, push]
  | succ i =>
    change Sum.elim ρ (Fin.snoc xs x) (Sum.map id Fin.castSucc (r i)) = Sum.elim ρ xs (r i)
    cases h : r i with
    | inl j => rfl
    | inr j => simp

theorem term_correct (M : Type) [s : lang.Structure M] {n : Nat}
    (xs : Fin n → M) (t : Nat ⊕ Fin n) :
    (toTerm t).realize (Sum.elim (fun e : Empty => nomatch e) xs) = Sum.elim (readNames M) xs t := by
  cases t with
  | inl i =>
    change s.funMap (CSymbol.name i) (fun j => (Fin.elim0 j : TTerm n).realize
      (Sum.elim (fun e : Empty => nomatch e) xs)) = s.funMap (CSymbol.name i) Fin.elim0
    apply congrArg (s.funMap (CSymbol.name i))
    funext j
    exact Fin.elim0 j
  | inr j => rfl

-- Work directly with a single supplied structure to avoid instance changes
-- between the original model and its reconstructed reduct.
theorem translate_correct (M : Type) [s : lang.Structure M] [Nonempty M] (f : Form) :
    ∀ (n : Nat) (r : Nat → Nat ⊕ Fin n) (xs : Fin n → M),
      (translate f n r).Realize (fun e : Empty => nomatch e) xs ↔
      SEval (U (readReduct M)) (B (readReduct M)) (assign (readNames M) xs r) f := by
  induction f with
  | unary u i =>
    intro n r xs
    change s.RelMap RSymbol.esse (fun _ => (toTerm (r i)).realize
      (Sum.elim (fun e : Empty => nomatch e) xs)) ↔
      s.RelMap RSymbol.esse (fun _ => assign (readNames M) xs r i)
    simp only [term_correct, assign]
  | binary b i j =>
    intro n r xs
    change s.RelMap RSymbol.dep (fun k => ((![toTerm (r i),toTerm (r j)] : Fin 2 → TTerm n) k).realize
      (Sum.elim (fun e : Empty => nomatch e) xs)) ↔
      s.RelMap RSymbol.dep ![assign (readNames M) xs r i, assign (readNames M) xs r j]
    have he : (fun k => ((![toTerm (r i),toTerm (r j)] : Fin 2 → TTerm n) k).realize
        (Sum.elim (fun e : Empty => nomatch e) xs)) =
        ![assign (readNames M) xs r i, assign (readNames M) xs r j] := by
      funext k
      fin_cases k <;> simp [assign, term_correct]
    rw [he]
  | equal i j =>
    intro n r xs
    change ((toTerm (r i)).realize (Sum.elim (fun e : Empty => nomatch e) xs) =
      (toTerm (r j)).realize (Sum.elim (fun e : Empty => nomatch e) xs)) ↔
      assign (readNames M) xs r i = assign (readNames M) xs r j
    simp only [term_correct, assign]
  | bot => intro n r xs; rfl
  | imp f g ihf ihg =>
    intro n r xs
    change ((translate f n r).Realize (fun e : Empty => nomatch e) xs →
      (translate g n r).Realize (fun e : Empty => nomatch e) xs) ↔
      (SEval (U (readReduct M)) (B (readReduct M)) (assign (readNames M) xs r) f →
       SEval (U (readReduct M)) (B (readReduct M)) (assign (readNames M) xs r) g)
    rw [ihf, ihg]
  | all f ih =>
    intro n r xs
    change (∀ x : M, (translate f (n+1) (extend r)).Realize (fun e : Empty => nomatch e) (Fin.snoc xs x)) ↔
      ∀ x : M, SEval (U (readReduct M)) (B (readReduct M)) (push x (assign (readNames M) xs r)) f
    apply forall_congr'
    intro x
    apply (ih (n+1) (extend r) (Fin.snoc xs x)).trans
    exact iff_of_eq (congrArg (fun η : Nat → M =>
      SEval (U (readReduct M)) (B (readReduct M)) η f)
      (assign_extend (readNames M) xs r x))

theorem sentence_correct (M : Type) [lang.Structure M] [Nonempty M] (f : Form) :
    (sentence f).Realize M ↔ SEval (U (readReduct M)) (B (readReduct M)) (readNames M) f := by
  have h := translate_correct M f 0 Sum.inl (default : Fin 0 → M)
  have hv : (default : Empty → M) = (fun e : Empty => nomatch e) := by
    funext e; cases e
  change (translate f 0 Sum.inl).Realize (default : Empty → M) (default : Fin 0 → M) ↔ _
  rw [hv]
  exact h

theorem read_esse (A : Reduct) (ρ : Nat → A.D) (x : A.D) :
    (@readReduct A.D (mkStructure A ρ) A.inhabited).E x ↔ A.E x := Iff.rfl

theorem read_dep (A : Reduct) (ρ : Nat → A.D) (x y : A.D) :
    (@readReduct A.D (mkStructure A ρ) A.inhabited).R x y ↔ A.R x y := Iff.rfl

theorem read_names (A : Reduct) (ρ : Nat → A.D) :
    @readNames A.D (mkStructure A ρ) = ρ := rfl

theorem read_roundtrip (A : Reduct) (ρ : Nat → A.D) :
    @readReduct A.D (mkStructure A ρ) A.inhabited = A := by
  cases A
  rfl

theorem sentence_from_model (A : Reduct) (ρ : Nat → A.D) (f : Form) :
    @FirstOrder.Language.Sentence.Realize lang A.D (mkStructure A ρ) (sentence f) ↔
    SEval (U A) (B A) ρ f := by
  exact @sentence_correct A.D (mkStructure A ρ) A.inhabited f

def translatedTheory (T : Theory) : lang.Theory := {p | ∃ f, T f ∧ sentence f = p}

theorem translated_model_iff (T : Theory) (A : Reduct) (ρ : Nat → A.D) :
    @FirstOrder.Language.Theory.Model lang A.D (mkStructure A ρ) (translatedTheory T) ↔ JointModels T A ρ := by
  apply (@FirstOrder.Language.Theory.model_iff lang A.D (mkStructure A ρ) (translatedTheory T)).trans
  constructor
  · intro h f hf
    exact (sentence_from_model A ρ f).mp (h (sentence f) ⟨f,hf,rfl⟩)
  · intro h p hp
    obtain ⟨f,hf,rfl⟩ := hp
    exact (sentence_from_model A ρ f).mpr (h f hf)

theorem finite_preimages (T : Theory) (L : List lang.Sentence)
    (h : ∀ p, p ∈ L → p ∈ translatedTheory T) :
    ∃ K : List Form, (∀ f, f ∈ K → T f) ∧
      ∀ p, p ∈ L → ∃ f, f ∈ K ∧ sentence f = p := by
  induction L with
  | nil => exact ⟨[],by simp,by simp⟩
  | cons p L ih =>
    obtain ⟨f,hf,he⟩ := h p (by simp)
    obtain ⟨K,hK,hcover⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨f::K,?_,?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hf
      · exact hK g hg
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨f,by simp,he⟩
      · obtain ⟨g,hg,hge⟩ := hcover q hq
        exact ⟨g,List.mem_cons_of_mem _ hg,hge⟩

theorem translated_finitely_sat (T : Theory) (h : JointFiniteSat T) :
    (translatedTheory T).IsFinitelySatisfiable := by
  classical
  intro s hs
  obtain ⟨K,hK,hcover⟩ := finite_preimages T s.toList (fun p hp => hs (by simpa using hp))
  obtain ⟨A,ρ,hA⟩ := h K hK
  letI : lang.Structure A.D := mkStructure A ρ
  letI : Nonempty A.D := A.inhabited
  letI : FirstOrder.Language.Theory.Model A.D (s : lang.Theory) :=
    (FirstOrder.Language.Theory.model_iff (s : lang.Theory)).mpr (by
      intro p hp
      obtain ⟨f,hf,he⟩ := hcover p (by simpa using hp)
      rw [← he]
      exact (sentence_from_model A ρ f).mpr (hA f hf))
  exact FirstOrder.Language.Theory.Model.isSatisfiable (T := (s : lang.Theory)) A.D

theorem translated_satisfiable_iff (T : Theory) :
    (translatedTheory T).IsSatisfiable ↔ ∃ A ρ, JointModels T A ρ := by
  constructor
  · rintro ⟨M⟩
    let A := readReduct M.Carrier
    let ρ := readNames M.Carrier
    refine ⟨A,ρ,?_⟩
    intro f hf
    exact (sentence_correct M.Carrier f).mp
      (M.is_model.realize_of_mem (sentence f) ⟨f,hf,rfl⟩)
  · rintro ⟨A,ρ,h⟩
    letI : lang.Structure A.D := mkStructure A ρ
    letI : Nonempty A.D := A.inhabited
    letI : FirstOrder.Language.Theory.Model A.D (translatedTheory T) := (translated_model_iff T A ρ).mpr h
    exact FirstOrder.Language.Theory.Model.isSatisfiable (T := translatedTheory T) A.D

theorem constant_compactness : ConstantCompactness := by
  intro T h
  apply (translated_satisfiable_iff T).mp
  exact FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr
    (translated_finitely_sat T h)

theorem sentence_compactness : SentenceCompactness := by
  intro T ht hf
  have hj : JointFiniteSat T := by
    intro K hK
    obtain ⟨A,hA⟩ := hf K hK
    obtain ⟨a⟩ := A.inhabited
    exact ⟨A,fun _ => a,fun f h => hA f h _⟩
  obtain ⟨A,ρ,hA⟩ := constant_compactness T hj
  exact ⟨A,(joint_closed_models ht A ρ).mp hA⟩

theorem unbounded_has_infinite_model {T : Theory} (ht : ClosedTheory T)
    (h : ∀ n, ∃ A, Models T A ∧ AtLeast A n) :
    ∃ A, Models T A ∧ Unbounded A ∧ ¬ Finite {x : A.D // A.E x} := by
  obtain ⟨A,hA,hu⟩ := compactness_unbounded sentence_compactness ht h
  exact ⟨A,hA,hu,unbounded_not_finite A hu⟩

theorem finite_models_uniform_bound {T : Theory} (ht : ClosedTheory T)
    (hf : ∀ A, Models T A → Finite {x : A.D // A.E x}) :
    ∃ n, ∀ A, Models T A → ¬ AtLeast A n :=
  compactness_uniform_bound sentence_compactness ht (fun A h => (finite_bound_iff A).mpr (hf A h))

theorem finite_roots_not_axiomatizable :
    ¬ ∃ T : Theory, ClosedTheory T ∧ ∀ A : Reduct,
      Models T A ↔ Models TCommon A ∧ Finite {x : A.D // A.E x} :=
  common_finite_not_axiomatizable sentence_compactness

theorem arbitrarily_long_chains_have_regress {T : Theory} (ht : ClosedTheory T)
    (h : ∀ N, ∃ (A : Reduct) (ρ : Nat → A.D), Models T A ∧
      ∀ i, i < N → A.R (ρ (i+1)) (ρ i)) : ∃ A, Models T A ∧ Descends A :=
  compactness_descending constant_compactness ht h

theorem wellFounded_models_uniform_depth {T : Theory} (ht : ClosedTheory T)
    (hw : ∀ A, Models T A → WellFounded A.R) :
    ∃ N, ∀ (A : Reduct) (ρ : Nat → A.D), Models T A →
      ¬ (∀ i, i < N → A.R (ρ (i+1)) (ρ i)) :=
  compactness_uniform_depth constant_compactness ht hw

theorem wellFounded_not_axiomatizable :
    ¬ ∃ T : Theory, ClosedTheory T ∧ ∀ A : Reduct, Models T A ↔ WellFounded A.R :=
  wf_not_axiomatizable constant_compactness

end OIT.UnifiedMetaphysicsPhase19

#print axioms OIT.UnifiedMetaphysicsPhase19.assign_extend
#print axioms OIT.UnifiedMetaphysicsPhase19.term_correct
#print axioms OIT.UnifiedMetaphysicsPhase19.translate_correct
#print axioms OIT.UnifiedMetaphysicsPhase19.sentence_correct
#print axioms OIT.UnifiedMetaphysicsPhase19.read_esse
#print axioms OIT.UnifiedMetaphysicsPhase19.read_dep
#print axioms OIT.UnifiedMetaphysicsPhase19.read_names
#print axioms OIT.UnifiedMetaphysicsPhase19.read_roundtrip
#print axioms OIT.UnifiedMetaphysicsPhase19.sentence_from_model
#print axioms OIT.UnifiedMetaphysicsPhase19.translated_model_iff
#print axioms OIT.UnifiedMetaphysicsPhase19.finite_preimages
#print axioms OIT.UnifiedMetaphysicsPhase19.translated_finitely_sat
#print axioms OIT.UnifiedMetaphysicsPhase19.translated_satisfiable_iff
#print axioms OIT.UnifiedMetaphysicsPhase19.constant_compactness
#print axioms OIT.UnifiedMetaphysicsPhase19.sentence_compactness
#print axioms OIT.UnifiedMetaphysicsPhase19.unbounded_has_infinite_model
#print axioms OIT.UnifiedMetaphysicsPhase19.finite_models_uniform_bound
#print axioms OIT.UnifiedMetaphysicsPhase19.finite_roots_not_axiomatizable
#print axioms OIT.UnifiedMetaphysicsPhase19.arbitrarily_long_chains_have_regress
#print axioms OIT.UnifiedMetaphysicsPhase19.wellFounded_models_uniform_depth
#print axioms OIT.UnifiedMetaphysicsPhase19.wellFounded_not_axiomatizable

#eval Lean.versionString

/- Phase XX: Löwenheim–Skolem for the exact Phase XVII sentence language,
   transported via the verified Phase XIX Mathlib translation. All
   cardinalities are in universe 0, as required by Reduct.D : Type.
   Cardinal arithmetic is metatheory, not an object-language axiom. -/
namespace OIT.UnifiedMetaphysicsPhase20
open OIT.StructuralIndiscernibilityAudit (Scoped)
open OIT.UnifiedMetaphysicsPhase17
open OIT.UnifiedMetaphysicsPhase18
open OIT.UnifiedMetaphysicsPhase19

abbrev Roots (A : Reduct) := {x : A.D // A.E x}
abbrev Receivers (A : Reduct) := {x : A.D // ¬ A.E x}

def codeC : (Σ n, CSymbol n) → Nat
  | ⟨_, .name i⟩ => i

def codeR : (Σ n, RSymbol n) → Bool
  | ⟨_, .esse⟩ => false
  | ⟨_, .dep⟩ => true

theorem codeC_injective : Function.Injective codeC := by
  intro x y h
  obtain ⟨n,s⟩ := x
  obtain ⟨m,t⟩ := y
  cases s with
  | name i =>
    cases t with
    | name j =>
      change i = j at h
      cases h
      rfl

theorem codeR_injective : Function.Injective codeR := by
  intro x y h
  obtain ⟨n,s⟩ := x
  obtain ⟨m,t⟩ := y
  cases s <;> cases t <;> first | rfl | simp [codeR] at h

theorem language_countable : lang.card ≤ Cardinal.aleph0 := by
  letI : Countable (Σ n, CSymbol n) := Function.Injective.countable codeC_injective
  letI : Countable (Σ n, RSymbol n) := Function.Injective.countable codeR_injective
  change Cardinal.mk ((Σ n, CSymbol n) ⊕ (Σ n, RSymbol n)) ≤ Cardinal.aleph0
  exact Cardinal.mk_le_aleph0

-- Joint satisfaction includes arbitrary assignments of the auxiliary constants.
-- Closed theories recover the original semantics, with no named roots required.
theorem joint_cardinality {T : Theory} (A : Reduct) (ρ : Nat → A.D)
    (h : JointModels T A ρ) (hi : Infinite A.D) (κ : Cardinal.{0})
    (hκ : Cardinal.aleph0 ≤ κ) :
    ∃ (C : Reduct) (σ : Nat → C.D), JointModels T C σ ∧ Cardinal.mk C.D = κ := by
  letI : lang.Structure A.D := mkStructure A ρ
  letI : Nonempty A.D := A.inhabited
  letI : FirstOrder.Language.Theory.Model A.D (translatedTheory T) :=
    (translated_model_iff T A ρ).mpr h
  let M := FirstOrder.Language.Theory.ModelType.of (translatedTheory T) A.D
  have hM : Infinite M.Carrier := hi
  obtain ⟨N,hN⟩ := FirstOrder.Language.Theory.exists_model_card_eq
    (T := translatedTheory T) ⟨M,hM⟩ κ hκ (by simpa using le_trans language_countable hκ)
  let C := readReduct N.Carrier
  let σ := readNames N.Carrier
  refine ⟨C,σ,?_,?_⟩
  · intro f hf
    exact (sentence_correct N.Carrier f).mp
      (N.is_model.realize_of_mem (sentence f) ⟨f,hf,rfl⟩)
  · exact hN

theorem all_infinite_cardinalities {T : Theory} (ht : ClosedTheory T)
    (A : Reduct) (hA : Models T A) (hi : Infinite A.D)
    (κ : Cardinal.{0}) (hκ : Cardinal.aleph0 ≤ κ) :
    ∃ C, Models T C ∧ Cardinal.mk C.D = κ := by
  obtain ⟨a⟩ := A.inhabited
  obtain ⟨C,σ,hC,hcard⟩ := joint_cardinality A (fun _ => a)
    (fun f hf => hA f hf _) hi κ hκ
  exact ⟨C,(joint_closed_models ht C σ).mp hC,hcard⟩

theorem countable_model {T : Theory} (ht : ClosedTheory T)
    (A : Reduct) (hA : Models T A) (hi : Infinite A.D) :
    ∃ C, Models T C ∧ Countable C.D ∧ Infinite C.D := by
  obtain ⟨C,hC,hcard⟩ := all_infinite_cardinalities ht A hA hi Cardinal.aleph0 le_rfl
  exact ⟨C,hC,Cardinal.mk_le_aleph0_iff.mp (le_of_eq hcard),
    Cardinal.aleph0_le_mk_iff.mp (le_of_eq hcard.symm)⟩

theorem iso_cardinality {A C : Reduct} (h : Isomorphic A C) :
    Cardinal.mk A.D = Cardinal.mk C.D := by
  obtain ⟨e,_,_⟩ := h
  exact Cardinal.mk_congr e

theorem iso_root_cardinality {A C : Reduct} (h : Isomorphic A C) :
    Cardinal.mk (Roots A) = Cardinal.mk (Roots C) := by
  obtain ⟨e,he,_⟩ := h
  let r : Roots A ≃ Roots C :=
    { toFun := fun x => ⟨e x.val,(he x.val).mp x.property⟩
      invFun := fun y => ⟨e.symm y.val,(he (e.symm y.val)).mpr (by simpa using y.property)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  exact Cardinal.mk_congr r

theorem full_closed (A : Reduct) : ClosedTheory (FullTheory A) :=
  fun _ h => h.1

theorem full_models_self (A : Reduct) : Models (FullTheory A) A :=
  fun _ h => h.2

theorem elementary_all_cardinalities (A : Reduct) (hi : Infinite A.D)
    (κ : Cardinal.{0}) (hκ : Cardinal.aleph0 ≤ κ) :
    ∃ C, ElemEq A C ∧ Cardinal.mk C.D = κ := by
  obtain ⟨C,hC,hcard⟩ := all_infinite_cardinalities (full_closed A) A (full_models_self A) hi κ hκ
  exact ⟨C,(fullTheory_models_iff A C).mp hC,hcard⟩

theorem elementary_cardinality_gap (A : Reduct) (hi : Infinite A.D)
    (κ μ : Cardinal.{0}) (hk : Cardinal.aleph0 ≤ κ) (hm : Cardinal.aleph0 ≤ μ)
    (hne : κ ≠ μ) :
    ∃ C D, ElemEq A C ∧ ElemEq A D ∧ ElemEq C D ∧
      Cardinal.mk C.D = κ ∧ Cardinal.mk D.D = μ ∧ ¬ Isomorphic C D := by
  obtain ⟨C,hC,hc⟩ := elementary_all_cardinalities A hi κ hk
  obtain ⟨D,hD,hd⟩ := elementary_all_cardinalities A hi μ hm
  refine ⟨C,D,hC,hD,fun f hf => (hC f hf).symm.trans (hD f hf),hc,hd,?_⟩
  intro h
  exact hne (hc.symm.trans ((iso_cardinality h).trans hd))

theorem infinite_not_categorical {T : Theory} (ht : ClosedTheory T)
    (A : Reduct) (hA : Models T A) (hi : Infinite A.D) : ¬ Categorical T := by
  obtain ⟨C,hC,hc⟩ := all_infinite_cardinalities ht A hA hi Cardinal.aleph0 le_rfl
  obtain ⟨D,hD,hd⟩ := all_infinite_cardinalities ht A hA hi
    (2 ^ Cardinal.aleph0) (le_of_lt (Cardinal.cantor Cardinal.aleph0))
  intro h
  exact (ne_of_lt (Cardinal.cantor Cardinal.aleph0))
    (hc.symm.trans ((iso_cardinality (h C D hC hD)).trans hd))

theorem complete_not_absolute_categorical (A : Reduct) (hi : Infinite A.D) :
    SemComplete (FullTheory A) ∧ ¬ Categorical (FullTheory A) :=
  ⟨fullTheory_complete A,infinite_not_categorical (full_closed A) A (full_models_self A) hi⟩

-- Root-cardinality conclusion requires a restriction on the complement.
-- With exactly one receiver, the entire infinite domain has the root cardinal.
theorem one_receiver_card (A : Reduct) (h : OneReceiver A) :
    Cardinal.mk (Receivers A) = 1 := by
  obtain ⟨a,ha,hu⟩ := h
  let e : Receivers A ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨a,ha⟩
      left_inv := fun x => Subtype.ext ((hu x.val x.property).symm)
      right_inv := fun x => by cases x; rfl }
  simpa using Cardinal.mk_congr e

theorem domain_root_receiver_card (A : Reduct) :
    Cardinal.mk A.D = Cardinal.mk (Roots A) + Cardinal.mk (Receivers A) := by
  classical
  calc
    Cardinal.mk A.D = Cardinal.mk (Roots A ⊕ Receivers A) := Cardinal.mk_congr (Equiv.sumCompl A.E).symm
    _ = _ := by simp

theorem one_receiver_infinite_root_card (A : Reduct) (h : OneReceiver A)
    (hi : Infinite A.D) : Cardinal.mk (Roots A) = Cardinal.mk A.D := by
  have he : Cardinal.mk A.D = Cardinal.mk (Roots A) + 1 :=
    (domain_root_receiver_card A).trans (by rw [one_receiver_card A h])
  have hinf : Cardinal.aleph0 ≤ Cardinal.mk A.D := Cardinal.aleph0_le_mk_iff.mpr hi
  have hr : Cardinal.aleph0 ≤ Cardinal.mk (Roots A) := by
    by_contra hn
    have hh : Cardinal.mk (Roots A) + 1 < Cardinal.aleph0 :=
      Cardinal.add_lt_aleph0_iff.mpr ⟨lt_of_not_ge hn,Cardinal.one_lt_aleph0⟩
    exact (not_lt_of_ge hinf) (he.symm ▸ hh)
  exact (he.trans (Cardinal.add_one_eq hr)).symm

theorem elementary_receiver {A C : Reduct} (h : ElemEq A C) :
    OneReceiver A ↔ OneReceiver C :=
  ((receiver_sat A).symm.trans (h receiverF receiver_scoped)).trans (receiver_sat C)

theorem elementary_root_counts {A C : Reduct} (h : ElemEq A C) (n : Nat) :
    AtLeast A n ↔ AtLeast C n :=
  ((count_sat A n).symm.trans (h (countF n) (count_scoped n))).trans (count_sat C n)

theorem elementary_unbounded {A C : Reduct} (h : ElemEq A C) : Unbounded A ↔ Unbounded C :=
  ⟨fun ha n => (elementary_root_counts h n).mp (ha n),
   fun hc n => (elementary_root_counts h n).mpr (hc n)⟩

theorem elementary_roots_all_cardinalities (A : Reduct) (hi : Infinite A.D)
    (hr : OneReceiver A) (κ : Cardinal.{0}) (hk : Cardinal.aleph0 ≤ κ) :
    ∃ C, ElemEq A C ∧ OneReceiver C ∧ Cardinal.mk C.D = κ ∧ Cardinal.mk (Roots C) = κ := by
  obtain ⟨C,hC,hcard⟩ := elementary_all_cardinalities A hi κ hk
  have hrc := (elementary_receiver hC).mp hr
  have hic : Infinite C.D := Cardinal.aleph0_le_mk_iff.mp (hcard.symm ▸ hk)
  exact ⟨C,hC,hrc,hcard,(one_receiver_infinite_root_card C hrc hic).trans hcard⟩

theorem canonical_nat_infinite : Infinite (canonical Nat).D := by
  apply Infinite.of_injective (fun n : Nat => (Sum.inl n : (canonical Nat).D))
  intro i j h
  exact Sum.inl.inj h

theorem common_root_spectrum (κ : Cardinal.{0}) (hk : Cardinal.aleph0 ≤ κ) :
    ∃ C, Models TCommon C ∧ ElemEq (canonical Nat) C ∧
      OneReceiver C ∧ Cardinal.mk (Roots C) = κ := by
  obtain ⟨C,hC,hr,_,hc⟩ := elementary_roots_all_cardinalities (canonical Nat)
    canonical_nat_infinite (canonical_receiver Nat) κ hk
  refine ⟨C,?_,hC,hr,hc⟩
  intro f hf
  rcases hf with he | he
  · subst f
    exact (receiver_sat C).mpr hr
  · subst f
    exact (hC flatF flat_scoped).mp ((flat_sat (canonical Nat)).mpr (canonical_flat Nat))

theorem same_complete_theory_different_roots (κ μ : Cardinal.{0})
    (hk : Cardinal.aleph0 ≤ κ) (hm : Cardinal.aleph0 ≤ μ) (hne : κ ≠ μ) :
    ∃ C D, Models TCommon C ∧ Models TCommon D ∧ ElemEq C D ∧
      OneReceiver C ∧ OneReceiver D ∧ Cardinal.mk (Roots C) = κ ∧
      Cardinal.mk (Roots D) = μ ∧ ¬ Isomorphic C D := by
  obtain ⟨C,hC,heC,hrC,hc⟩ := common_root_spectrum κ hk
  obtain ⟨D,hD,heD,hrD,hd⟩ := common_root_spectrum μ hm
  refine ⟨C,D,hC,hD,fun f hf => (heC f hf).symm.trans (heD f hf),hrC,hrD,hc,hd,?_⟩
  intro h
  exact hne (hc.symm.trans ((iso_root_cardinality h).trans hd))

-- In contrast, elementary equivalence preserves the first-order assertion
-- that there is exactly one root, even if total domain cardinality varies.
theorem elementary_one {A C : Reduct} (h : ElemEq A C) : One A ↔ One C :=
  ((one_sat A).symm.trans (h oneF one_scoped)).trans (one_sat C)

theorem unique_roots_infinite_spectrum {T : Theory} (ht : ClosedTheory T)
    (A : Reduct) (hA : Models T A) (hi : Infinite A.D) (ho : One A)
    (κ : Cardinal.{0}) (hk : Cardinal.aleph0 ≤ κ) :
    ∃ C, Models T C ∧ ElemEq A C ∧ One C ∧ Cardinal.mk C.D = κ := by
  obtain ⟨C,he,hcard⟩ := elementary_all_cardinalities A hi κ hk
  exact ⟨C,fun f hf => (he f (ht f hf)).mp (hA f hf),he,(elementary_one he).mp ho,hcard⟩

end OIT.UnifiedMetaphysicsPhase20

#print axioms OIT.UnifiedMetaphysicsPhase20.codeC_injective
#print axioms OIT.UnifiedMetaphysicsPhase20.codeR_injective
#print axioms OIT.UnifiedMetaphysicsPhase20.language_countable
#print axioms OIT.UnifiedMetaphysicsPhase20.joint_cardinality
#print axioms OIT.UnifiedMetaphysicsPhase20.all_infinite_cardinalities
#print axioms OIT.UnifiedMetaphysicsPhase20.countable_model
#print axioms OIT.UnifiedMetaphysicsPhase20.iso_cardinality
#print axioms OIT.UnifiedMetaphysicsPhase20.iso_root_cardinality
#print axioms OIT.UnifiedMetaphysicsPhase20.full_closed
#print axioms OIT.UnifiedMetaphysicsPhase20.full_models_self
#print axioms OIT.UnifiedMetaphysicsPhase20.elementary_all_cardinalities
#print axioms OIT.UnifiedMetaphysicsPhase20.elementary_cardinality_gap
#print axioms OIT.UnifiedMetaphysicsPhase20.infinite_not_categorical
#print axioms OIT.UnifiedMetaphysicsPhase20.complete_not_absolute_categorical
#print axioms OIT.UnifiedMetaphysicsPhase20.one_receiver_card
#print axioms OIT.UnifiedMetaphysicsPhase20.domain_root_receiver_card
#print axioms OIT.UnifiedMetaphysicsPhase20.one_receiver_infinite_root_card
#print axioms OIT.UnifiedMetaphysicsPhase20.elementary_receiver
#print axioms OIT.UnifiedMetaphysicsPhase20.elementary_root_counts
#print axioms OIT.UnifiedMetaphysicsPhase20.elementary_unbounded
#print axioms OIT.UnifiedMetaphysicsPhase20.elementary_roots_all_cardinalities
#print axioms OIT.UnifiedMetaphysicsPhase20.canonical_nat_infinite
#print axioms OIT.UnifiedMetaphysicsPhase20.common_root_spectrum
#print axioms OIT.UnifiedMetaphysicsPhase20.same_complete_theory_different_roots
#print axioms OIT.UnifiedMetaphysicsPhase20.elementary_one
#print axioms OIT.UnifiedMetaphysicsPhase20.unique_roots_infinite_spectrum

#eval Lean.versionString

/- Phase XXI: fixed-cardinality categoricity and a two-colour back-and-forth
   argument. Finite partial equality patterns are metatheoretic; every
   tested formula belongs to the original first-order language {E,R,=}. -/
namespace OIT.UnifiedMetaphysicsPhase21
open OIT
open OIT.DyadicV4 (push)
open OIT.StructuralIndiscernibilityAudit (SEval Scoped)
open OIT.UnifiedMetaphysicsPhase10 (Domain esse edge deep ExactDerived)
open OIT.UnifiedMetaphysicsPhase12 (RelationalRealization)
open OIT.UnifiedMetaphysicsPhase17
open OIT.UnifiedMetaphysicsPhase18
open OIT.UnifiedMetaphysicsPhase20 (Roots Receivers iso_root_cardinality one_receiver_card one_receiver_infinite_root_card)

def Pattern (A C : Reduct) (n : Nat) (ρ : Nat → A.D) (σ : Nat → C.D) : Prop :=
  (∀ i, i < n → (A.E (ρ i) ↔ C.E (σ i))) ∧
  (∀ i j, i < n → j < n → (ρ i = ρ j ↔ σ i = σ j))

def Rich (A : Reduct) : Prop := Infinite (Roots A) ∧ Infinite (Receivers A)

theorem pattern_zero (A C : Reduct) (ρ : Nat → A.D) (σ : Nat → C.D) : Pattern A C 0 ρ σ :=
  ⟨fun i hi => False.elim (Nat.not_lt_zero i hi),fun i _ hi _ => False.elim (Nat.not_lt_zero i hi)⟩

theorem pattern_symm {A C : Reduct} {n : Nat} {ρ : Nat → A.D} {σ : Nat → C.D}
    (h : Pattern A C n ρ σ) : Pattern C A n σ ρ :=
  ⟨fun i hi => (h.1 i hi).symm,fun i j hi hj => (h.2 i j hi hj).symm⟩

theorem fresh_point {X : Type} (P : X → Prop) (h : Infinite {x : X // P x})
    (ρ : Nat → X) (n : Nat) : ∃ x, P x ∧ ∀ i, i < n → x ≠ ρ i := by
  classical
  letI : Infinite {x : X // P x} := h
  by_contra hn
  have hc : ∀ x : {x : X // P x}, ∃ i : Fin n, ρ i.val = x.val := by
    intro x
    by_contra hno
    apply hn
    refine ⟨x.val,x.property,?_⟩
    intro i hi he
    exact hno ⟨⟨i,hi⟩,he.symm⟩
  let g : {x : X // P x} → Fin n := fun x => Classical.choose (hc x)
  have hg : ∀ x : {x : X // P x}, ρ (g x).val = x.val := fun x => Classical.choose_spec (hc x)
  have hinj : Function.Injective g := by
    intro x y he
    apply Subtype.ext
    exact (hg x).symm.trans ((congrArg (fun i : Fin n => ρ i.val) he).trans (hg y))
  letI : Finite {x : X // P x} := Finite.of_injective g hinj
  exact not_finite {x : X // P x}

theorem push_pattern {A C : Reduct} {n : Nat} {ρ : Nat → A.D} {σ : Nat → C.D}
    (h : Pattern A C n ρ σ) (x : A.D) (y : C.D)
    (he : A.E x ↔ C.E y) (hq : ∀ i, i < n → (x = ρ i ↔ y = σ i)) :
    Pattern A C (n+1) (push x ρ) (push y σ) := by
  constructor
  · intro i hi
    cases i with
    | zero => exact he
    | succ i => exact h.1 i (by omega)
  · intro i j hi hj
    cases i with
    | zero =>
      cases j with
      | zero => simp [push]
      | succ j => exact hq j (by omega)
    | succ i =>
      cases j with
      | zero =>
        change (ρ i = x ↔ σ i = y)
        exact ⟨fun a => ((hq i (by omega)).mp a.symm).symm,
          fun a => ((hq i (by omega)).mpr a.symm).symm⟩
      | succ j => exact h.2 i j (by omega) (by omega)

theorem extend_pattern {A C : Reduct} {n : Nat} {ρ : Nat → A.D} {σ : Nat → C.D}
    (h : Pattern A C n ρ σ) (hc : Rich C) (x : A.D) :
    ∃ y, Pattern A C (n+1) (push x ρ) (push y σ) := by
  classical
  by_cases hold : ∃ i, i < n ∧ x = ρ i
  · obtain ⟨i,hi,rfl⟩ := hold
    exact ⟨σ i,push_pattern h (ρ i) (σ i) (h.1 i hi) (fun j hj => h.2 i j hi hj)⟩
  · have hx : ∀ i, i < n → x ≠ ρ i := fun i hi he => hold ⟨i,hi,he⟩
    by_cases he : A.E x
    · obtain ⟨y,hy,hyf⟩ := fresh_point C.E hc.1 σ n
      refine ⟨y,push_pattern h x y ⟨fun _ => hy,fun _ => he⟩ ?_⟩
      intro i hi
      exact ⟨fun hh => False.elim (hx i hi hh),fun hh => False.elim (hyf i hi hh)⟩
    · obtain ⟨y,hy,hyf⟩ := fresh_point (fun y => ¬ C.E y) hc.2 σ n
      refine ⟨y,push_pattern h x y ⟨fun hh => False.elim (he hh),fun hh => False.elim (hy hh)⟩ ?_⟩
      intro i hi
      exact ⟨fun hh => False.elim (hx i hi hh),fun hh => False.elim (hyf i hi hh)⟩

theorem flat_formula_transfer {A C : Reduct} (ha : Flat A) (hc : Flat C)
    (hra : Rich A) (hrc : Rich C) :
    ∀ (f : Form) (n : Nat) (ρ : Nat → A.D) (σ : Nat → C.D), Scoped n f → Pattern A C n ρ σ →
      (SEval (U A) (B A) ρ f ↔ SEval (U C) (B C) σ f) := by
  intro f
  induction f with
  | unary u i =>
    intro n ρ σ hf hp
    exact hp.1 i hf
  | binary b i j =>
    intro n ρ σ hf hp
    change i < n ∧ j < n at hf
    change A.R (ρ i) (ρ j) ↔ C.R (σ i) (σ j)
    rw [ha,hc,hp.1 i hf.1,hp.1 j hf.2]
  | equal i j =>
    intro n ρ σ hf hp
    exact hp.2 i j hf.1 hf.2
  | bot => intro n ρ σ hf hp; rfl
  | imp f g ihf ihg =>
    intro n ρ σ hf hp
    change Scoped n f ∧ Scoped n g at hf
    change (SEval (U A) (B A) ρ f → SEval (U A) (B A) ρ g) ↔
      (SEval (U C) (B C) σ f → SEval (U C) (B C) σ g)
    have h1 := ihf n ρ σ hf.1 hp
    have h2 := ihg n ρ σ hf.2 hp
    exact ⟨fun h h' => h2.mp (h (h1.mpr h')),fun h h' => h2.mpr (h (h1.mp h'))⟩
  | all f ih =>
    intro n ρ σ hf hp
    change Scoped (n+1) f at hf
    change (∀ x, SEval (U A) (B A) (push x ρ) f) ↔
      (∀ y, SEval (U C) (B C) (push y σ) f)
    constructor
    · intro h y
      obtain ⟨x,hx⟩ := extend_pattern (pattern_symm hp) hra y
      exact (ih (n+1) (push x ρ) (push y σ) hf (pattern_symm hx)).mp (h x)
    · intro h x
      obtain ⟨y,hy⟩ := extend_pattern hp hrc x
      exact (ih (n+1) (push x ρ) (push y σ) hf hy).mpr (h y)

theorem flat_rich_elemEq {A C : Reduct} (ha : Flat A) (hc : Flat C)
    (hra : Rich A) (hrc : Rich C) : ElemEq A C := by
  intro f hf
  obtain ⟨a⟩ := A.inhabited
  obtain ⟨c⟩ := C.inhabited
  constructor
  · intro h σ
    exact (flat_formula_transfer ha hc hra hrc f 0 (fun _ => a) σ hf (pattern_zero _ _ _ _)).mp (h _)
  · intro h ρ
    exact (flat_formula_transfer ha hc hra hrc f 0 ρ (fun _ => c) hf (pattern_zero _ _ _ _)).mpr (h _)

abbrev flatPair (X : Type) {Y : Type} (b : Y) : Reduct := observed X (@emptyRel Y) b

def rootTypeEquiv (X : Type) {Y : Type} (b : Y) : X ≃ Roots (flatPair X b) where
  toFun x := ⟨Sum.inl x,True.intro⟩
  invFun x := match x with
    | ⟨Sum.inl z,_⟩ => z
    | ⟨Sum.inr _,h⟩ => False.elim h
  left_inv x := rfl
  right_inv x := by
    obtain ⟨x,h⟩ := x
    cases x with
    | inl z => rfl
    | inr z => exact False.elim h

def receiverTypeEquiv (X : Type) {Y : Type} (b : Y) : Y ≃ Receivers (flatPair X b) where
  toFun y := ⟨Sum.inr y,fun h => h⟩
  invFun y := match y with
    | ⟨Sum.inr z,_⟩ => z
    | ⟨Sum.inl _,h⟩ => False.elim (h True.intro)
  left_inv y := rfl
  right_inv y := by
    obtain ⟨y,h⟩ := y
    cases y with
    | inl z => exact False.elim (h True.intro)
    | inr z => rfl

theorem flatPair_flat (X : Type) {Y : Type} (b : Y) : Flat (flatPair X b) := by
  intro x y
  cases x <;> cases y <;> simp [flatPair,observed,esse,edge,emptyRel]

theorem flatPair_rich (X : Type) {Y : Type} (b : Y) (hx : Infinite X) (hy : Infinite Y) :
    Rich (flatPair X b) := by
  letI : Infinite X := hx
  letI : Infinite Y := hy
  exact ⟨Infinite.of_injective (rootTypeEquiv X b) (rootTypeEquiv X b).injective,
    Infinite.of_injective (receiverTypeEquiv X b) (receiverTypeEquiv X b).injective⟩

theorem flatPair_root_card (X : Type) {Y : Type} (b : Y) :
    Cardinal.mk (Roots (flatPair X b)) = Cardinal.mk X := Cardinal.mk_congr (rootTypeEquiv X b).symm

theorem flatPair_receiver_card (X : Type) {Y : Type} (b : Y) :
    Cardinal.mk (Receivers (flatPair X b)) = Cardinal.mk Y := Cardinal.mk_congr (receiverTypeEquiv X b).symm

theorem flatPair_realization (X : Type) {Y : Type} (a : X) (b : Y) :
    RelationalRealization (deep X (@emptyRel Y)) (@esse X Y) := by
  have hw : WellFounded (@emptyRel Y) := ⟨fun x => Acc.intro x (fun _ h => False.elim h)⟩
  apply (UnifiedMetaphysicsPhase12.relational_realization_iff _ _).mpr
  exact UnifiedMetaphysicsPhase11.family_strong (@emptyRel Y) X a b (fun _ h => h)
    (fun _ _ _ h _ => False.elim h) hw

theorem swapped_domain_card {X Y : Type} (a : X) (b : Y) :
    Cardinal.mk (flatPair X b).D = Cardinal.mk (flatPair Y a).D :=
  Cardinal.mk_congr (Equiv.sumComm X Y)

theorem swapped_elemEq {X Y : Type} (a : X) (b : Y) (hx : Infinite X) (hy : Infinite Y) :
    ElemEq (flatPair X b) (flatPair Y a) :=
  flat_rich_elemEq (flatPair_flat X b) (flatPair_flat Y a) (flatPair_rich X b hx hy) (flatPair_rich Y a hy hx)

theorem swapped_not_iso {X Y : Type} (a : X) (b : Y) (hne : Cardinal.mk X ≠ Cardinal.mk Y) :
    ¬ Isomorphic (flatPair X b) (flatPair Y a) := by
  intro h
  exact hne ((flatPair_root_card X b).symm.trans ((iso_root_cardinality h).trans (flatPair_root_card Y a)))

-- A fixed total cardinal does not determine the cardinal of either colour.
theorem same_card_complete_different_roots {X Y : Type} (a : X) (b : Y)
    (hx : Infinite X) (hy : Infinite Y) (hne : Cardinal.mk X ≠ Cardinal.mk Y) :
    ElemEq (flatPair X b) (flatPair Y a) ∧
    Cardinal.mk (flatPair X b).D = Cardinal.mk (flatPair Y a).D ∧
    Cardinal.mk (Roots (flatPair X b)) ≠ Cardinal.mk (Roots (flatPair Y a)) ∧
    ¬ Isomorphic (flatPair X b) (flatPair Y a) ∧
    RelationalRealization (deep X (@emptyRel Y)) (@esse X Y) ∧
    RelationalRealization (deep Y (@emptyRel X)) (@esse Y X) := by
  refine ⟨swapped_elemEq a b hx hy,swapped_domain_card a b,?_,swapped_not_iso a b hne,
    flatPair_realization X a b,flatPair_realization Y b a⟩
  intro h
  exact hne ((flatPair_root_card X b).symm.trans (h.trans (flatPair_root_card Y a)))

def CategoricalAt (T : Theory) (κ : Cardinal.{0}) : Prop :=
  ∀ A C, Models T A → Models T C → Cardinal.mk A.D = κ → Cardinal.mk C.D = κ → Isomorphic A C

theorem full_not_categorical_at {X Y : Type} (a : X) (b : Y)
    (hx : Infinite X) (hy : Infinite Y) (hne : Cardinal.mk X ≠ Cardinal.mk Y) :
    SemComplete (FullTheory (flatPair X b)) ∧
    ¬ CategoricalAt (FullTheory (flatPair X b)) (Cardinal.mk (flatPair X b).D) := by
  refine ⟨fullTheory_complete _,?_⟩
  intro h
  exact swapped_not_iso a b hne (h _ _ (UnifiedMetaphysicsPhase20.full_models_self _)
    ((fullTheory_models_iff _ _).mpr (swapped_elemEq a b hx hy)) rfl (swapped_domain_card a b).symm)

-- Concrete countable/uncountable colours without a cardinal-arithmetic API.
theorem nat_set_no_surjection (f : Nat → Set Nat) : ¬ Function.Surjective f := by
  intro h
  obtain ⟨n,hn⟩ := h {i | i ∉ f i}
  have he : n ∈ f n ↔ n ∉ f n := by
    change n ∈ f n ↔ n ∈ {i | i ∉ f i}
    rw [← hn]
  by_cases hh : n ∈ f n
  · exact (he.mp hh) hh
  · exact hh (he.mpr hh)

theorem nat_set_card_ne : Cardinal.mk Nat ≠ Cardinal.mk (Set Nat) := by
  intro h
  have he : Nonempty (Nat ≃ Set Nat) := by
    first | exact Cardinal.eq.mp h | exact Cardinal.mk_eq_mk_iff.mp h | exact?
  obtain ⟨e⟩ := he
  exact nat_set_no_surjection e e.surjective

theorem set_nat_infinite : Infinite (Set Nat) := by
  apply Infinite.of_injective (fun n : Nat => ({n} : Set Nat))
  intro i j h
  change ({i} : Set Nat) = {j} at h
  have hi : i ∈ ({i} : Set Nat) := by simp
  rw [h] at hi
  simpa using hi

theorem concrete_same_card_gap :
    ElemEq (flatPair Nat (∅ : Set Nat)) (flatPair (Set Nat) 0) ∧
    Cardinal.mk (flatPair Nat (∅ : Set Nat)).D = Cardinal.mk (flatPair (Set Nat) 0).D ∧
    ¬ Isomorphic (flatPair Nat (∅ : Set Nat)) (flatPair (Set Nat) 0) := by
  exact ⟨swapped_elemEq 0 (∅ : Set Nat) inferInstance set_nat_infinite,
    swapped_domain_card 0 (∅ : Set Nat),swapped_not_iso 0 (∅ : Set Nat) nat_set_card_ne⟩

-- A separate construction varies finite root counts while keeping the
-- entire derived domain and its relation fixed, even at total cardinal ℵ₀.
def singleNat : Unit ⊕ Nat → Nat
  | Sum.inl _ => 0
  | Sum.inr n => n+1

def twinNat : Bool ⊕ Nat → Nat
  | Sum.inl false => 0
  | Sum.inl true => 1
  | Sum.inr n => n+2

theorem singleNat_bijective : Function.Bijective singleNat := by
  constructor
  · intro x y h
    cases x with
    | inl a =>
      cases y with
      | inl b => cases a; cases b; rfl
      | inr n => change 0 = n+1 at h; omega
    | inr n =>
      cases y with
      | inl a => change n+1 = 0 at h; omega
      | inr m =>
        have he : n = m := by change n+1 = m+1 at h; omega
        exact congrArg Sum.inr he
  · intro n
    cases n with
    | zero => exact ⟨Sum.inl (),rfl⟩
    | succ n => exact ⟨Sum.inr n,rfl⟩

theorem twinNat_bijective : Function.Bijective twinNat := by
  constructor
  · intro x y h
    cases x with
    | inl a =>
      cases y with
      | inl b => cases a <;> cases b <;> simp [twinNat] at h ⊢
      | inr n => cases a <;> simp [twinNat] at h <;> omega
    | inr n =>
      cases y with
      | inl a => cases a <;> simp [twinNat] at h <;> omega
      | inr m =>
        have he : n = m := by change n+2 = m+2 at h; omega
        exact congrArg Sum.inr he
  · intro n
    cases n with
    | zero => exact ⟨Sum.inl false,rfl⟩
    | succ n =>
      cases n with
      | zero => exact ⟨Sum.inl true,rfl⟩
      | succ n => exact ⟨Sum.inr n,by simp [twinNat,Nat.add_assoc]⟩

theorem fixed_countable_domain_one_or_two (S : Nat → Nat → Prop)
    (hi : ∀ y, ¬ S y y) (ht : ∀ u v w, S u v → S v w → S u w) (hw : WellFounded S) :
    Cardinal.mk (observed Unit S 0).D = Cardinal.mk (observed Bool S 0).D ∧
    One (observed Unit S 0) ∧ ¬ One (observed Bool S 0) ∧
    EqFreeElemEq (observed Bool S 0) (observed Unit S 0) ∧
    ¬ ElemEq (observed Unit S 0) (observed Bool S 0) ∧
    RelationalRealization (deep Unit S) (@esse Unit Nat) ∧
    RelationalRealization (deep Bool S) (@esse Bool Nat) ∧
    ExactDerived (deep Unit S) (@esse Unit Nat) S ∧
    ExactDerived (deep Bool S) (@esse Bool Nat) S := by
  classical
  let e := (Equiv.ofBijective singleNat singleNat_bijective).trans (Equiv.ofBijective twinNat twinNat_bijective).symm
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := fixed_derived_elementary_gap S 0 hi ht hw
  exact ⟨Cardinal.mk_congr e,observed_single_one S 0,observed_twin_not_one S 0,h5,h6,h1,h2,h3,h4⟩

end OIT.UnifiedMetaphysicsPhase21

#print axioms OIT.UnifiedMetaphysicsPhase21.pattern_zero
#print axioms OIT.UnifiedMetaphysicsPhase21.pattern_symm
#print axioms OIT.UnifiedMetaphysicsPhase21.fresh_point
#print axioms OIT.UnifiedMetaphysicsPhase21.push_pattern
#print axioms OIT.UnifiedMetaphysicsPhase21.extend_pattern
#print axioms OIT.UnifiedMetaphysicsPhase21.flat_formula_transfer
#print axioms OIT.UnifiedMetaphysicsPhase21.flat_rich_elemEq
#print axioms OIT.UnifiedMetaphysicsPhase21.flatPair_flat
#print axioms OIT.UnifiedMetaphysicsPhase21.flatPair_rich
#print axioms OIT.UnifiedMetaphysicsPhase21.flatPair_root_card
#print axioms OIT.UnifiedMetaphysicsPhase21.flatPair_receiver_card
#print axioms OIT.UnifiedMetaphysicsPhase21.flatPair_realization
#print axioms OIT.UnifiedMetaphysicsPhase21.swapped_domain_card
#print axioms OIT.UnifiedMetaphysicsPhase21.swapped_elemEq
#print axioms OIT.UnifiedMetaphysicsPhase21.swapped_not_iso
#print axioms OIT.UnifiedMetaphysicsPhase21.same_card_complete_different_roots
#print axioms OIT.UnifiedMetaphysicsPhase21.full_not_categorical_at
#print axioms OIT.UnifiedMetaphysicsPhase21.nat_set_no_surjection
#print axioms OIT.UnifiedMetaphysicsPhase21.nat_set_card_ne
#print axioms OIT.UnifiedMetaphysicsPhase21.set_nat_infinite
#print axioms OIT.UnifiedMetaphysicsPhase21.concrete_same_card_gap
#print axioms OIT.UnifiedMetaphysicsPhase21.singleNat_bijective
#print axioms OIT.UnifiedMetaphysicsPhase21.twinNat_bijective
#print axioms OIT.UnifiedMetaphysicsPhase21.fixed_countable_domain_one_or_two

#eval Lean.versionString

/- Phase XXII: exact two-colour flat classification and countable categoricity.
   The object language is the same first-order language with equality as XVII–XXI.
   No new axioms; only the flat fragment is classified here. -/
namespace OIT.UnifiedMetaphysicsPhase22
open OIT.StructuralIndiscernibilityAudit (SEval Scoped)
open OIT.DyadicV4 (push)
open OIT.UnifiedMetaphysicsPhase17
open OIT.UnifiedMetaphysicsPhase18
open OIT.UnifiedMetaphysicsPhase20 (Roots Receivers iso_root_cardinality)
open OIT.UnifiedMetaphysicsPhase21 (Rich flat_rich_elemEq flatPair flatPair_flat flatPair_rich CategoricalAt)

-- Recolouring is a semantic device; it does not assert that the complement is a root class.
def recolour (A : Reduct) : Reduct := ⟨A.D,A.inhabited,fun x => ¬ A.E x,A.R⟩

def flipF : Form → Form
  | .unary u i => negF (.unary u i)
  | .binary b i j => .binary b i j
  | .equal i j => .equal i j
  | .bot => .bot
  | .imp f g => .imp (flipF f) (flipF g)
  | .all f => .all (flipF f)

theorem flip_scoped (f : Form) (n : Nat) (h : Scoped n f) : Scoped n (flipF f) := by
  induction f generalizing n with
  | unary u i => exact ⟨h,True.intro⟩
  | binary b i j => exact h
  | equal i j => exact h
  | bot => exact h
  | imp f g ihf ihg => exact ⟨ihf n h.1,ihg n h.2⟩
  | all f ih => exact ih (n+1) h

theorem flip_eval (A : Reduct) (f : Form) (ρ : Nat → A.D) :
    SEval (U A) (B A) ρ (flipF f) ↔ SEval (U (recolour A)) (B (recolour A)) ρ f := by
  induction f generalizing ρ with
  | unary u i => rfl
  | binary b i j => rfl
  | equal i j => rfl
  | bot => rfl
  | imp f g ihf ihg =>
    change (SEval (U A) (B A) ρ (flipF f) → SEval (U A) (B A) ρ (flipF g)) ↔ _
    exact ⟨fun h hf => (ihg ρ).mp (h ((ihf ρ).mpr hf)),
      fun h hf => (ihg ρ).mpr (h ((ihf ρ).mp hf))⟩
  | all f ih =>
    change (∀ x, SEval (U A) (B A) (push x ρ) (flipF f)) ↔
      (∀ x, SEval (U (recolour A)) (B (recolour A)) (push x ρ) f)
    exact ⟨fun h x => (ih (push x ρ)).mp (h x),fun h x => (ih (push x ρ)).mpr (h x)⟩

theorem flip_sat (A : Reduct) (f : Form) : Sat A (flipF f) ↔ Sat (recolour A) f :=
  ⟨fun h ρ => (flip_eval A f ρ).mp (h ρ),fun h ρ => (flip_eval A f ρ).mpr (h ρ)⟩

def receiverCountF (n : Nat) : Form := flipF (countF n)

theorem receiver_count_scoped (n : Nat) : Scoped 0 (receiverCountF n) :=
  flip_scoped _ _ (count_scoped n)

theorem receiver_count_sat (A : Reduct) (n : Nat) :
    Sat A (receiverCountF n) ↔ AtLeast (recolour A) n :=
  (flip_sat A _).trans (count_sat (recolour A) n)

theorem unbounded_iff_infinite (A : Reduct) : Unbounded A ↔ Infinite (Roots A) := by
  classical
  constructor
  · intro h
    by_contra hn
    have hf : Finite (Roots A) := by
      rcases finite_or_infinite (Roots A) with hf | hi
      · exact hf
      · exact False.elim (hn hi)
    exact unbounded_not_finite A h hf
  · intro h n
    by_contra hn
    letI : Infinite (Roots A) := h
    letI : Finite (Roots A) := missing_count_finite A n hn
    exact not_finite (Roots A)

theorem rich_iff_counts (A : Reduct) : Rich A ↔
    (∀ n, Sat A (countF n)) ∧ (∀ n, Sat A (receiverCountF n)) := by
  constructor
  · rintro ⟨hr,hc⟩
    exact ⟨fun n => (count_sat A n).mpr ((unbounded_iff_infinite A).mpr hr n),
      fun n => (receiver_count_sat A n).mpr ((unbounded_iff_infinite (recolour A)).mpr hc n)⟩
  · rintro ⟨hr,hc⟩
    exact ⟨(unbounded_iff_infinite A).mp (fun n => (count_sat A n).mp (hr n)),
      (unbounded_iff_infinite (recolour A)).mp (fun n => (receiver_count_sat A n).mp (hc n))⟩

theorem elemEq_flat {A C : Reduct} (h : ElemEq A C) : Flat A ↔ Flat C :=
  (flat_sat A).symm.trans ((h flatF flat_scoped).trans (flat_sat C))

theorem elemEq_rich {A C : Reduct} (h : ElemEq A C) : Rich A ↔ Rich C := by
  rw [rich_iff_counts,rich_iff_counts]
  exact ⟨fun ha => ⟨fun n => (h _ (count_scoped n)).mp (ha.1 n),
    fun n => (h _ (receiver_count_scoped n)).mp (ha.2 n)⟩,
    fun hc => ⟨fun n => (h _ (count_scoped n)).mpr (hc.1 n),
    fun n => (h _ (receiver_count_scoped n)).mpr (hc.2 n)⟩⟩

-- Isomorphism requires both colour-cardinalities; in the flat fragment that suffices.
theorem iso_receiver_cardinality {A C : Reduct} (h : Isomorphic A C) :
    Cardinal.mk (Receivers A) = Cardinal.mk (Receivers C) := by
  obtain ⟨e,he,_⟩ := h
  let r : Receivers A ≃ Receivers C :=
    { toFun := fun x => ⟨e x.val,fun h => x.property ((he x.val).mpr h)⟩
      invFun := fun y => ⟨e.symm y.val,fun h => y.property (by simpa using (he (e.symm y.val)).mp h)⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }
  exact Cardinal.mk_congr r

noncomputable def colourEquiv {A C : Reduct} (r : Roots A ≃ Roots C)
    (s : Receivers A ≃ Receivers C) : A.D ≃ C.D := by
  classical
  exact (Equiv.sumCompl A.E).symm.trans ((Equiv.sumCongr r s).trans (Equiv.sumCompl C.E))

theorem colourEquiv_preserves {A C : Reduct} (r : Roots A ≃ Roots C)
    (s : Receivers A ≃ Receivers C) (x : A.D) : A.E x ↔ C.E (colourEquiv r s x) := by
  classical
  obtain ⟨z,hz⟩ := (Equiv.sumCompl A.E).surjective x
  subst x
  cases z with
  | inl a =>
    have he : colourEquiv r s ((Equiv.sumCompl A.E) (Sum.inl a)) = (r a).val := by
      unfold colourEquiv
      simp
    rw [he]
    exact ⟨fun _ => (r a).property,fun _ => a.property⟩
  | inr a =>
    have he : colourEquiv r s ((Equiv.sumCompl A.E) (Sum.inr a)) = (s a).val := by
      unfold colourEquiv
      simp
    rw [he]
    exact ⟨fun h => False.elim (a.property h),fun h => False.elim ((s a).property h)⟩

theorem flat_iso_of_colour_equiv {A C : Reduct} (ha : Flat A) (hc : Flat C)
    (r : Roots A ≃ Roots C) (s : Receivers A ≃ Receivers C) : Isomorphic A C := by
  refine ⟨colourEquiv r s,colourEquiv_preserves r s,?_⟩
  intro x y
  rw [ha,hc,← colourEquiv_preserves r s x,← colourEquiv_preserves r s y]

theorem flat_iso_iff_colour_cards {A C : Reduct} (ha : Flat A) (hc : Flat C) :
    Isomorphic A C ↔ (Cardinal.mk (Roots A) = Cardinal.mk (Roots C) ∧
      Cardinal.mk (Receivers A) = Cardinal.mk (Receivers C)) := by
  constructor
  · intro h
    exact ⟨iso_root_cardinality h,iso_receiver_cardinality h⟩
  · rintro ⟨hr,hs⟩
    obtain ⟨r⟩ := Cardinal.eq.mp hr
    obtain ⟨s⟩ := Cardinal.eq.mp hs
    exact flat_iso_of_colour_equiv ha hc r s

-- An explicit theory of all finite lower bounds in each colour plus flatness.
def RichFlatTheory : Theory := fun f =>
  f = flatF ∨ (∃ n, f = countF n) ∨ ∃ n, f = receiverCountF n

theorem rich_flat_closed : ClosedTheory RichFlatTheory := by
  intro f hf
  rcases hf with h | h | h
  · rw [h]; exact flat_scoped
  · obtain ⟨n,rfl⟩ := h; exact count_scoped n
  · obtain ⟨n,rfl⟩ := h; exact receiver_count_scoped n

theorem rich_flat_models_iff (A : Reduct) : Models RichFlatTheory A ↔ Flat A ∧ Rich A := by
  constructor
  · intro h
    refine ⟨(flat_sat A).mp (h _ (Or.inl rfl)),(rich_iff_counts A).mpr ?_⟩
    exact ⟨fun n => h _ (Or.inr (Or.inl ⟨n,rfl⟩)),fun n => h _ (Or.inr (Or.inr ⟨n,rfl⟩))⟩
  · rintro ⟨hf,hr⟩ f h
    have hc := (rich_iff_counts A).mp hr
    rcases h with h | h | h
    · rw [h]; exact (flat_sat A).mpr hf
    · obtain ⟨n,rfl⟩ := h; exact hc.1 n
    · obtain ⟨n,rfl⟩ := h; exact hc.2 n

theorem rich_flat_complete : SemComplete RichFlatTheory := by
  intro A C ha hc
  obtain ⟨haf,har⟩ := (rich_flat_models_iff A).mp ha
  obtain ⟨hcf,hcr⟩ := (rich_flat_models_iff C).mp hc
  exact flat_rich_elemEq haf hcf har hcr

theorem rich_flat_satisfiable : Satisfiable RichFlatTheory :=
  ⟨flatPair Nat 0,(rich_flat_models_iff _).mpr ⟨flatPair_flat Nat 0,
    flatPair_rich Nat 0 inferInstance (show Infinite Nat from inferInstance)⟩⟩

theorem rich_flat_full_models_iff {A : Reduct} (hf : Flat A) (hr : Rich A) (C : Reduct) :
    Models (FullTheory A) C ↔ Models RichFlatTheory C := by
  rw [fullTheory_models_iff,rich_flat_models_iff]
  exact ⟨fun h => ⟨(elemEq_flat h).mp hf,(elemEq_rich h).mp hr⟩,
    fun h => flat_rich_elemEq hf h.1 hr h.2⟩

theorem countable_colour_cards (A : Reduct) (h : Cardinal.mk A.D = Cardinal.aleph0) (hr : Rich A) :
    Cardinal.mk (Roots A) = Cardinal.aleph0 ∧ Cardinal.mk (Receivers A) = Cardinal.aleph0 := by
  letI : Countable A.D := Cardinal.mk_le_aleph0_iff.mp (le_of_eq h)
  exact ⟨le_antisymm (Cardinal.mk_le_aleph0_iff.mpr (inferInstance : Countable (Roots A)))
      (Cardinal.aleph0_le_mk_iff.mpr hr.1),
    le_antisymm (Cardinal.mk_le_aleph0_iff.mpr (inferInstance : Countable (Receivers A)))
      (Cardinal.aleph0_le_mk_iff.mpr hr.2)⟩

theorem rich_flat_countable_categorical : CategoricalAt RichFlatTheory Cardinal.aleph0 := by
  intro A C ha hc hA hC
  obtain ⟨haf,har⟩ := (rich_flat_models_iff A).mp ha
  obtain ⟨hcf,hcr⟩ := (rich_flat_models_iff C).mp hc
  obtain ⟨hAr,hAc⟩ := countable_colour_cards A hA har
  obtain ⟨hCr,hCc⟩ := countable_colour_cards C hC hcr
  exact (flat_iso_iff_colour_cards haf hcf).mpr ⟨hAr.trans hCr.symm,hAc.trans hCc.symm⟩

theorem rich_flat_non_categorical_at_distinct_colours {X Y : Type} (a : X) (b : Y)
    (hx : Infinite X) (hy : Infinite Y) (hne : Cardinal.mk X ≠ Cardinal.mk Y) :
    ¬ CategoricalAt RichFlatTheory (Cardinal.mk (flatPair X b).D) := by
  intro h
  have hA : Models RichFlatTheory (flatPair X b) :=
    (rich_flat_models_iff _).mpr ⟨flatPair_flat X b,flatPair_rich X b hx hy⟩
  have hC : Models RichFlatTheory (flatPair Y a) :=
    (rich_flat_models_iff _).mpr ⟨flatPair_flat Y a,flatPair_rich Y a hy hx⟩
  exact OIT.UnifiedMetaphysicsPhase21.swapped_not_iso a b hne
    (h _ _ hA hC rfl (OIT.UnifiedMetaphysicsPhase21.swapped_domain_card a b).symm)

theorem rich_flat_complete_countable_not_absolute : SemComplete RichFlatTheory ∧
    CategoricalAt RichFlatTheory Cardinal.aleph0 ∧
    ¬ CategoricalAt RichFlatTheory (Cardinal.mk (flatPair Nat (∅ : Set Nat)).D) :=
  ⟨rich_flat_complete,rich_flat_countable_categorical,
    rich_flat_non_categorical_at_distinct_colours 0 (∅ : Set Nat) inferInstance
      OIT.UnifiedMetaphysicsPhase21.set_nat_infinite OIT.UnifiedMetaphysicsPhase21.nat_set_card_ne⟩

end OIT.UnifiedMetaphysicsPhase22

#print axioms OIT.UnifiedMetaphysicsPhase22.flip_scoped
#print axioms OIT.UnifiedMetaphysicsPhase22.flip_eval
#print axioms OIT.UnifiedMetaphysicsPhase22.flip_sat
#print axioms OIT.UnifiedMetaphysicsPhase22.receiver_count_scoped
#print axioms OIT.UnifiedMetaphysicsPhase22.receiver_count_sat
#print axioms OIT.UnifiedMetaphysicsPhase22.unbounded_iff_infinite
#print axioms OIT.UnifiedMetaphysicsPhase22.rich_iff_counts
#print axioms OIT.UnifiedMetaphysicsPhase22.elemEq_flat
#print axioms OIT.UnifiedMetaphysicsPhase22.elemEq_rich
#print axioms OIT.UnifiedMetaphysicsPhase22.iso_receiver_cardinality
#print axioms OIT.UnifiedMetaphysicsPhase22.colourEquiv_preserves
#print axioms OIT.UnifiedMetaphysicsPhase22.flat_iso_of_colour_equiv
#print axioms OIT.UnifiedMetaphysicsPhase22.flat_iso_iff_colour_cards
#print axioms OIT.UnifiedMetaphysicsPhase22.rich_flat_closed
#print axioms OIT.UnifiedMetaphysicsPhase22.rich_flat_models_iff
#print axioms OIT.UnifiedMetaphysicsPhase22.rich_flat_complete
#print axioms OIT.UnifiedMetaphysicsPhase22.rich_flat_satisfiable
#print axioms OIT.UnifiedMetaphysicsPhase22.rich_flat_full_models_iff
#print axioms OIT.UnifiedMetaphysicsPhase22.countable_colour_cards
#print axioms OIT.UnifiedMetaphysicsPhase22.rich_flat_countable_categorical
#print axioms OIT.UnifiedMetaphysicsPhase22.rich_flat_non_categorical_at_distinct_colours
#print axioms OIT.UnifiedMetaphysicsPhase22.rich_flat_complete_countable_not_absolute

#eval Lean.versionString

/- Phase XXIII: quantifier elimination and definability in the rich flat fragment.
   The target language is the existing first-order language with equality.
   The elimination proof uses a finite Boolean decision tree over colour and
   equality atoms, not an additional object-language axiom or a second-order
   quantifier. This is a semantic existence proof of an equivalent formula. -/
namespace OIT.UnifiedMetaphysicsPhase23
open OIT.StructuralIndiscernibilityAudit (SEval Scoped)
open OIT.UnifiedMetaphysicsPhase17
open OIT.UnifiedMetaphysicsPhase21 (Pattern Rich flat_formula_transfer fresh_point)
open OIT.UnifiedMetaphysicsPhase22 (RichFlatTheory rich_flat_models_iff)

-- A stronger normal form than quantifier-free: no dependence atoms either.
def Pure : Form → Prop
  | .unary _ _ => True
  | .equal _ _ => True
  | .bot => True
  | .imp f g => Pure f ∧ Pure g
  | .binary _ _ _ => False
  | .all _ => False

def QuantifierFree : Form → Prop
  | .unary _ _ => True
  | .binary _ _ _ => True
  | .equal _ _ => True
  | .bot => True
  | .imp f g => QuantifierFree f ∧ QuantifierFree g
  | .all _ => False

theorem pure_quantifierFree (f : Form) (h : Pure f) : QuantifierFree f := by
  induction f with
  | unary u i => exact True.intro
  | binary b i j => exact False.elim h
  | equal i j => exact True.intro
  | bot => exact True.intro
  | imp f g ihf ihg => exact ⟨ihf h.1,ihg h.2⟩
  | all f ih => exact False.elim h

-- Semantic states are metatheoretic objects, not variables of the object language.
structure State where
  A : Reduct
  rho : Nat → A.D

def Truth (s : State) (f : Form) : Prop := SEval (U s.A) (B s.A) s.rho f

theorem truth_neg (s : State) (f : Form) : Truth s (negF f) ↔ ¬ Truth s f :=
  eval_neg s.A s.rho f

theorem truth_and (s : State) (f g : Form) : Truth s (andF f g) ↔ Truth s f ∧ Truth s g :=
  eval_and s.A s.rho f g

theorem truth_or (s : State) (f g : Form) : Truth s (orF f g) ↔ Truth s f ∨ Truth s g :=
  eval_or s.A s.rho f g

-- All relevant colour and equality atoms for n free variables.
def atoms (n : Nat) : List Form :=
  (List.range n).map (fun i => .unary () i) ++
    (List.range n).flatMap (fun i => (List.range n).map (fun j => .equal i j))

theorem unary_mem_atoms {n i : Nat} (hi : i < n) :
    (.unary () i : Form) ∈ atoms n := by
  apply List.mem_append.mpr
  left
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

theorem equal_mem_atoms {n i j : Nat} (hi : i < n) (hj : j < n) :
    (.equal i j : Form) ∈ atoms n := by
  apply List.mem_append.mpr
  right
  exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩

theorem atoms_pure_scoped {n : Nat} {f : Form} (hf : f ∈ atoms n) : Pure f ∧ Scoped n f := by
  unfold atoms at hf
  rcases List.mem_append.mp hf with h | h
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
    exact ⟨True.intro,List.mem_range.mp hi⟩
  · obtain ⟨i,hi,hjMap⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hjRange,rfl⟩ := List.mem_map.mp hjMap
    exact ⟨True.intro,List.mem_range.mp hi,List.mem_range.mp hjRange⟩

-- Agreement on this finite list is precisely the pattern from Phase XXI.
theorem atoms_agree_iff_pattern (s t : State) (n : Nat) :
    (∀ a, a ∈ atoms n → (Truth s a ↔ Truth t a)) ↔ Pattern s.A t.A n s.rho t.rho := by
  constructor
  · intro h
    exact ⟨fun i hi => h _ (unary_mem_atoms hi),fun i j hi hj => h _ (equal_mem_atoms hi hj)⟩
  · intro h a ha
    unfold atoms at ha
    rcases List.mem_append.mp ha with h1 | h2
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h1
      exact h.1 i (List.mem_range.mp hi)
    · obtain ⟨i,hi,hjMap⟩ := List.mem_flatMap.mp h2
      obtain ⟨j,hjRange,rfl⟩ := List.mem_map.mp hjMap
      exact h.2 i j (List.mem_range.mp hi) (List.mem_range.mp hjRange)

-- Finite Boolean synthesis: a predicate constant on the truth patterns of a
-- finite list of atoms has a Boolean formula in those atoms on the given class.
theorem finite_boolean_synthesis (n : Nat) (l : List Form) :
    ∀ (D P : State → Prop),
      (∀ a, a ∈ l → Pure a ∧ Scoped n a) →
      (∀ s t, D s → D t → (∀ a, a ∈ l → (Truth s a ↔ Truth t a)) → (P s ↔ P t)) →
      ∃ g : Form, Pure g ∧ Scoped n g ∧ ∀ s, D s → (Truth s g ↔ P s) := by
  classical
  induction l with
  | nil =>
    intro D P _ h
    by_cases he : ∃ s, D s ∧ P s
    · obtain ⟨t,ht,hp⟩ := he
      refine ⟨.imp .bot .bot,⟨True.intro,True.intro⟩,⟨True.intro,True.intro⟩,?_⟩
      intro s hs
      change (False → False) ↔ P s
      exact ⟨fun _ => (h s t hs ht (fun a ha => False.elim (by simpa using ha))).mpr hp,
        fun _ hf => hf⟩
    · refine ⟨.bot,True.intro,True.intro,?_⟩
      intro s hs
      change False ↔ P s
      exact ⟨False.elim,fun hp => he ⟨s,hs,hp⟩⟩
  | cons a l ih =>
    intro D P hl h
    have ha := hl a (by simp)
    have hl' : ∀ b, b ∈ l → Pure b ∧ Scoped n b :=
      fun b hb => hl b (List.mem_cons_of_mem a hb)
    have hpos : ∀ s t, (D s ∧ Truth s a) → (D t ∧ Truth t a) →
        (∀ b, b ∈ l → (Truth s b ↔ Truth t b)) → (P s ↔ P t) := by
      intro s t hs ht hb
      apply h s t hs.1 ht.1
      intro b hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨fun _ => ht.2,fun _ => hs.2⟩
      · exact hb b hm
    have hneg : ∀ s t, (D s ∧ ¬ Truth s a) → (D t ∧ ¬ Truth t a) →
        (∀ b, b ∈ l → (Truth s b ↔ Truth t b)) → (P s ↔ P t) := by
      intro s t hs ht hb
      apply h s t hs.1 ht.1
      intro b hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨fun hp => False.elim (hs.2 hp),fun hp => False.elim (ht.2 hp)⟩
      · exact hb b hm
    obtain ⟨g,hgp,hgs,hg⟩ := ih (fun s => D s ∧ Truth s a) P hl' hpos
    obtain ⟨k,hkp,hks,hk⟩ := ih (fun s => D s ∧ ¬ Truth s a) P hl' hneg
    refine ⟨orF (andF a g) (andF (negF a) k),?_,?_,?_⟩
    · simp [orF,andF,negF,Pure,ha.1,hgp,hkp]
    · simp [orF,andF,negF,Scoped,ha.2,hgs,hks]
    · intro s hs
      simp only [truth_or,truth_and,truth_neg]
      by_cases hp : Truth s a
      · have he := hg s ⟨hs,hp⟩
        tauto
      · have he := hk s ⟨hs,hp⟩
        tauto

-- Main theorem: a single pure formula works uniformly in every model of T.
theorem rich_flat_pure_elimination (f : Form) (n : Nat) (hf : Scoped n f) :
    ∃ g : Form, Pure g ∧ Scoped n g ∧
      ∀ (A : Reduct), Models RichFlatTheory A → ∀ ρ,
        (SEval (U A) (B A) ρ f ↔ SEval (U A) (B A) ρ g) := by
  have hinv : ∀ s t : State, (Flat s.A ∧ Rich s.A) → (Flat t.A ∧ Rich t.A) →
      (∀ a, a ∈ atoms n → (Truth s a ↔ Truth t a)) → (Truth s f ↔ Truth t f) := by
    intro s t hs ht h
    exact flat_formula_transfer hs.1 ht.1 hs.2 ht.2 f n s.rho t.rho hf
      ((atoms_agree_iff_pattern s t n).mp h)
  obtain ⟨g,hgp,hgs,hg⟩ := finite_boolean_synthesis n (atoms n)
    (fun s => Flat s.A ∧ Rich s.A) (fun s => Truth s f) (fun _ h => atoms_pure_scoped h) hinv
  refine ⟨g,hgp,hgs,?_⟩
  intro A hA ρ
  exact (hg ⟨A,ρ⟩ ((rich_flat_models_iff A).mp hA)).symm

theorem rich_flat_quantifier_elimination (f : Form) (n : Nat) (hf : Scoped n f) :
    ∃ g : Form, QuantifierFree g ∧ Scoped n g ∧
      ∀ (A : Reduct), Models RichFlatTheory A → ∀ ρ,
        (SEval (U A) (B A) ρ f ↔ SEval (U A) (B A) ρ g) := by
  obtain ⟨g,hp,hs,he⟩ := rich_flat_pure_elimination f n hf
  exact ⟨g,pure_quantifierFree g hp,hs,he⟩

-- A parameter-free unary formula has the same truth value on any two points
-- of the same colour, even in different rich flat models.
theorem unary_colour_transfer {A C : Reduct} (ha : Flat A) (hc : Flat C)
    (hra : Rich A) (hrc : Rich C) (f : Form) (hf : Scoped 1 f)
    (x : A.D) (y : C.D) (he : A.E x ↔ C.E y) :
    SEval (U A) (B A) (fun _ => x) f ↔ SEval (U C) (B C) (fun _ => y) f := by
  apply flat_formula_transfer ha hc hra hrc f 1 (fun _ => x) (fun _ => y) hf
  exact ⟨fun _ _ => he,fun _ _ _ _ => ⟨fun _ => rfl,fun _ => rfl⟩⟩

def UnaryTruth (A : Reduct) (f : Form) (x : A.D) : Prop := SEval (U A) (B A) (fun _ => x) f

theorem unary_four_classes (A : Reduct) (ha : Flat A) (hr : Rich A)
    (f : Form) (hf : Scoped 1 f) :
    (∀ x, UnaryTruth A f x) ∨ (∀ x, ¬ UnaryTruth A f x) ∨
    (∀ x, UnaryTruth A f x ↔ A.E x) ∨ (∀ x, UnaryTruth A f x ↔ ¬ A.E x) := by
  classical
  obtain ⟨a,hae,_⟩ := fresh_point A.E hr.1 (fun _ => Classical.choice A.inhabited) 0
  obtain ⟨b,hbe,_⟩ := fresh_point (fun x => ¬ A.E x) hr.2 (fun _ => a) 0
  have hroot : ∀ x, A.E x → (UnaryTruth A f x ↔ UnaryTruth A f a) := by
    intro x hx
    exact unary_colour_transfer ha ha hr hr f hf x a ⟨fun _ => hae,fun _ => hx⟩
  have hrec : ∀ x, ¬ A.E x → (UnaryTruth A f x ↔ UnaryTruth A f b) := by
    intro x hx
    exact unary_colour_transfer ha ha hr hr f hf x b
      ⟨fun h => False.elim (hx h),fun h => False.elim (hbe h)⟩
  by_cases hp : UnaryTruth A f a <;> by_cases hq : UnaryTruth A f b
  · left
    intro x
    by_cases hx : A.E x
    · exact (hroot x hx).mpr hp
    · exact (hrec x hx).mpr hq
  · right; right; left
    intro x
    by_cases hx : A.E x
    · exact ⟨fun _ => hx,fun _ => (hroot x hx).mpr hp⟩
    · exact ⟨fun h => False.elim (hq ((hrec x hx).mp h)),fun h => False.elim (hx h)⟩
  · right; right; right
    intro x
    by_cases hx : A.E x
    · exact ⟨fun h => False.elim (hp ((hroot x hx).mp h)),fun h => False.elim (h hx)⟩
    · exact ⟨fun _ => hx,fun _ => (hrec x hx).mpr hq⟩
  · right; left
    intro x h
    by_cases hx : A.E x
    · exact hp ((hroot x hx).mp h)
    · exact hq ((hrec x hx).mp h)

-- Finite parameters can only single out an element already named among them.
theorem fresh_parameter_transfer (A : Reduct) (ha : Flat A) (hr : Rich A)
    (f : Form) (n : Nat) (hf : Scoped (n+1) f) (ρ : Nat → A.D) (x y : A.D)
    (he : A.E x ↔ A.E y) (hx : ∀ i, i < n → x ≠ ρ i)
    (hy : ∀ i, i < n → y ≠ ρ i) :
    SEval (U A) (B A) (OIT.DyadicV4.push x ρ) f ↔
    SEval (U A) (B A) (OIT.DyadicV4.push y ρ) f := by
  have hp : Pattern A A n ρ ρ := ⟨fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
  have hq : ∀ i, i < n → (x = ρ i ↔ y = ρ i) := by
    intro i hi
    exact ⟨fun h => False.elim (hx i hi h),fun h => False.elim (hy i hi h)⟩
  exact flat_formula_transfer ha ha hr hr f (n+1) _ _ hf
    (OIT.UnifiedMetaphysicsPhase21.push_pattern hp x y he hq)

theorem singleton_definable_only_named (A : Reduct) (ha : Flat A) (hr : Rich A)
    (f : Form) (n : Nat) (hf : Scoped (n+1) f) (ρ : Nat → A.D) (x : A.D)
    (hd : ∀ y, SEval (U A) (B A) (OIT.DyadicV4.push y ρ) f ↔ y = x) :
    ∃ i, i < n ∧ x = ρ i := by
  classical
  by_contra hn
  have hx : ∀ i, i < n → x ≠ ρ i := fun i hi h => hn ⟨i,hi,h⟩
  let σ := OIT.DyadicV4.push x ρ
  have hnew : ∃ y, (A.E x ↔ A.E y) ∧ y ≠ x ∧ ∀ i, i < n → y ≠ ρ i := by
    by_cases he : A.E x
    · obtain ⟨y,hy,hf'⟩ := fresh_point A.E hr.1 σ (n+1)
      refine ⟨y,⟨fun _ => hy,fun _ => he⟩,hf' 0 (by omega),?_⟩
      intro i hi
      exact hf' (i+1) (by omega)
    · obtain ⟨y,hy,hf'⟩ := fresh_point (fun y => ¬ A.E y) hr.2 σ (n+1)
      refine ⟨y,⟨fun h => False.elim (he h),fun h => False.elim (hy h)⟩,hf' 0 (by omega),?_⟩
      intro i hi
      exact hf' (i+1) (by omega)
  obtain ⟨y,he,hyx,hy⟩ := hnew
  exact hyx ((hd y).mp ((fresh_parameter_transfer A ha hr f n hf ρ x y he hx hy).mp ((hd x).mpr rfl)))

theorem no_parameter_free_singleton (A : Reduct) (ha : Flat A) (hr : Rich A)
    (f : Form) (hf : Scoped 1 f) (ρ : Nat → A.D) (x : A.D) :
    ¬ (∀ y, SEval (U A) (B A) (OIT.DyadicV4.push y ρ) f ↔ y = x) := by
  intro hd
  obtain ⟨i,hi,_⟩ := singleton_definable_only_named A ha hr f 0 hf ρ x hd
  exact Nat.not_lt_zero i hi

-- Conversely, a named element has a defining equality formula.
theorem named_singleton_definable (A : Reduct) (n : Nat) (ρ : Nat → A.D) (i : Nat) (hi : i < n) :
    ∃ f : Form, Pure f ∧ Scoped (n+1) f ∧
      ∀ y, SEval (U A) (B A) (OIT.DyadicV4.push y ρ) f ↔ y = ρ i := by
  refine ⟨.equal 0 (i+1),True.intro,⟨by omega,by omega⟩,?_⟩
  intro y
  rfl

theorem singleton_definable_iff_named (A : Reduct) (ha : Flat A) (hr : Rich A)
    (n : Nat) (ρ : Nat → A.D) (x : A.D) :
    (∃ f : Form, Scoped (n+1) f ∧ ∀ y, SEval (U A) (B A) (OIT.DyadicV4.push y ρ) f ↔ y = x) ↔
    ∃ i, i < n ∧ x = ρ i := by
  constructor
  · rintro ⟨f,hf,hd⟩
    exact singleton_definable_only_named A ha hr f n hf ρ x hd
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨f,_,hs,he⟩ := named_singleton_definable A n ρ i hi
    exact ⟨f,hs,he⟩

-- Model-theoretic definable closure is exactly the finite parameter set here.
-- This conclusion is about the reduct language, not arbitrary expansions.

-- Closed quantifier-free formulas cannot distinguish ANY two structures in
-- this constant-free relational language. Thus the rich restriction matters.
theorem qf_sentence_transfer (A C : Reduct) (f : Form) (hq : QuantifierFree f)
    (hs : Scoped 0 f) (rho : Nat → A.D) (sigma : Nat → C.D) :
    SEval (U A) (B A) rho f ↔ SEval (U C) (B C) sigma f := by
  induction f with
  | unary u i => exact False.elim (Nat.not_lt_zero i hs)
  | binary b i j => exact False.elim (Nat.not_lt_zero i hs.1)
  | equal i j => exact False.elim (Nat.not_lt_zero i hs.1)
  | bot => rfl
  | imp f g ihf ihg =>
    have h1 := ihf hq.1 hs.1
    have h2 := ihg hq.2 hs.2
    change (SEval (U A) (B A) rho f → SEval (U A) (B A) rho g) ↔
      (SEval (U C) (B C) sigma f → SEval (U C) (B C) sigma g)
    exact ⟨fun h hf => h2.mp (h (h1.mpr hf)),fun h hf => h2.mpr (h (h1.mp hf))⟩
  | all f ih => exact False.elim hq

theorem common_no_uniform_qe :
    ¬ ∃ g : Form, QuantifierFree g ∧ Scoped 0 g ∧
      ∀ A : Reduct, Models TCommon A → ∀ rho,
        (SEval (U A) (B A) rho oneF ↔ SEval (U A) (B A) rho g) := by
  rintro ⟨g,hq,hs,h⟩
  let A := canonical Unit
  let C := canonical Bool
  obtain ⟨a⟩ := A.inhabited
  obtain ⟨c⟩ := C.inhabited
  have hA := h A common_single_model (fun _ => a)
  have hC := h C common_twin_model (fun _ => c)
  have ha := (one_eval A (fun _ => a)).mpr canonical_one
  have hg := hA.mp ha
  have hc := (qf_sentence_transfer A C g hq hs (fun _ => a) (fun _ => c)).mp hg
  exact (two_not_one canonical_two) ((one_eval C (fun _ => c)).mp (hC.mpr hc))

end OIT.UnifiedMetaphysicsPhase23

#print axioms OIT.UnifiedMetaphysicsPhase23.pure_quantifierFree
#print axioms OIT.UnifiedMetaphysicsPhase23.truth_neg
#print axioms OIT.UnifiedMetaphysicsPhase23.truth_and
#print axioms OIT.UnifiedMetaphysicsPhase23.truth_or
#print axioms OIT.UnifiedMetaphysicsPhase23.unary_mem_atoms
#print axioms OIT.UnifiedMetaphysicsPhase23.equal_mem_atoms
#print axioms OIT.UnifiedMetaphysicsPhase23.atoms_pure_scoped
#print axioms OIT.UnifiedMetaphysicsPhase23.atoms_agree_iff_pattern
#print axioms OIT.UnifiedMetaphysicsPhase23.finite_boolean_synthesis
#print axioms OIT.UnifiedMetaphysicsPhase23.rich_flat_pure_elimination
#print axioms OIT.UnifiedMetaphysicsPhase23.rich_flat_quantifier_elimination
#print axioms OIT.UnifiedMetaphysicsPhase23.unary_colour_transfer
#print axioms OIT.UnifiedMetaphysicsPhase23.unary_four_classes
#print axioms OIT.UnifiedMetaphysicsPhase23.fresh_parameter_transfer
#print axioms OIT.UnifiedMetaphysicsPhase23.singleton_definable_only_named
#print axioms OIT.UnifiedMetaphysicsPhase23.no_parameter_free_singleton
#print axioms OIT.UnifiedMetaphysicsPhase23.named_singleton_definable
#print axioms OIT.UnifiedMetaphysicsPhase23.singleton_definable_iff_named
#print axioms OIT.UnifiedMetaphysicsPhase23.qf_sentence_transfer
#print axioms OIT.UnifiedMetaphysicsPhase23.common_no_uniform_qe

#eval Lean.versionString

/- Phase XXIV: full elementary-equivalence classification of flat reducts.
   The two finite counting spectra are necessary and sufficient, including
   empty, finite, mixed and infinite colour classes. -/
namespace OIT.UnifiedMetaphysicsPhase24
open OIT.StructuralIndiscernibilityAudit (SEval Scoped)
open OIT.DyadicV4 (push)
open OIT.UnifiedMetaphysicsPhase17
open OIT.UnifiedMetaphysicsPhase18
open OIT.UnifiedMetaphysicsPhase21 (Pattern pattern_zero pattern_symm push_pattern)
open OIT.UnifiedMetaphysicsPhase22 (recolour receiverCountF receiver_count_sat receiver_count_scoped)

def SizeMatch {X Y : Type} (P : X → Prop) (Q : Y → Prop) : Prop :=
  ∀ k, (∃ e : Fin k → {x : X // P x}, Function.Injective e) ↔
    (∃ e : Fin k → {y : Y // Q y}, Function.Injective e)

def CountMatch (A C : Reduct) : Prop :=
  SizeMatch A.E C.E ∧ SizeMatch (fun x => ¬ A.E x) (fun y => ¬ C.E y)

theorem sizeMatch_symm {X Y : Type} {P : X → Prop} {Q : Y → Prop}
    (h : SizeMatch P Q) : SizeMatch Q P := fun k => (h k).symm

theorem countMatch_symm {A C : Reduct} (h : CountMatch A C) : CountMatch C A :=
  ⟨sizeMatch_symm h.1,sizeMatch_symm h.2⟩

-- If the target colour is exhausted by the tuple, its distinct occupied
-- values inject into the source tuple. An additional fresh source point
-- then contradicts the common finite counting spectrum.
theorem fresh_match {X Y : Type} (P : X → Prop) (Q : Y → Prop)
    (hm : SizeMatch P Q) (n : Nat) (ρ : Nat → X) (σ : Nat → Y)
    (hc : ∀ i, i < n → (P (ρ i) ↔ Q (σ i)))
    (he : ∀ i j, i < n → j < n → (ρ i = ρ j ↔ σ i = σ j))
    (x : X) (hx : P x) (hf : ∀ i, i < n → x ≠ ρ i) :
    ∃ y, Q y ∧ ∀ i, i < n → y ≠ σ i := by
  classical
  by_contra hn
  have cover : ∀ y : {y : Y // Q y}, ∃ i : Fin n, σ i.val = y.val := by
    intro y
    by_contra hno
    apply hn
    refine ⟨y.val,y.property,?_⟩
    intro i hi h
    exact hno ⟨⟨i,hi⟩,h.symm⟩
  let idx : {y : Y // Q y} → Fin n := fun y => Classical.choose (cover y)
  have hi : ∀ y, σ (idx y).val = y.val := fun y => Classical.choose_spec (cover y)
  have hinj : Function.Injective idx := by
    intro u v huv
    apply Subtype.ext
    exact (hi u).symm.trans ((congrArg (fun i : Fin n => σ i.val) huv).trans (hi v))
  letI : Finite {y : Y // Q y} := Finite.of_injective idx hinj
  letI : Fintype {y : Y // Q y} := Fintype.ofFinite _
  let g : {y : Y // Q y} → {x : X // P x} := fun y =>
    ⟨ρ (idx y).val,(hc _ (idx y).isLt).mpr (by rw [hi y]; exact y.property)⟩
  have hg : Function.Injective g := by
    intro u v huv
    have hρ : ρ (idx u).val = ρ (idx v).val := congrArg Subtype.val huv
    have hσ := (he _ _ (idx u).isLt (idx v).isLt).mp hρ
    exact Subtype.ext ((hi u).symm.trans (hσ.trans (hi v)))
  have hnew : ∀ y, (⟨x,hx⟩ : {x : X // P x}) ≠ g y := by
    intro y h
    exact hf _ (idx y).isLt (congrArg Subtype.val h)
  let j : Option {y : Y // Q y} → {x : X // P x} := fun o =>
    match o with | none => ⟨x,hx⟩ | some y => g y
  have hj : Function.Injective j := by
    intro a b hab
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => exact False.elim (hnew b hab)
    | some a =>
      cases b with
      | none => exact False.elim (hnew a hab.symm)
      | some b => exact congrArg some (hg hab)
  let e := Fintype.equivFin (Option {y : Y // Q y})
  obtain ⟨k,hk⟩ := (hm (Fintype.card (Option {y : Y // Q y}))).mp
    ⟨fun i => j (e.symm i),hj.comp e.symm.injective⟩
  have hle := Fintype.card_le_of_injective k hk
  rw [Fintype.card_fin, Fintype.card_option] at hle
  omega

theorem extend_count_pattern {A C : Reduct} {n : Nat} {ρ : Nat → A.D} {σ : Nat → C.D}
    (hp : Pattern A C n ρ σ) (hm : CountMatch A C) (x : A.D) :
    ∃ y, Pattern A C (n+1) (push x ρ) (push y σ) := by
  classical
  by_cases hold : ∃ i, i < n ∧ x = ρ i
  · obtain ⟨i,hi,rfl⟩ := hold
    exact ⟨σ i,push_pattern hp (ρ i) (σ i) (hp.1 i hi) (fun j hj => hp.2 i j hi hj)⟩
  · have hx : ∀ i, i < n → x ≠ ρ i := fun i hi h => hold ⟨i,hi,h⟩
    by_cases h : A.E x
    · obtain ⟨y,hy,hyf⟩ := fresh_match A.E C.E hm.1 n ρ σ hp.1 hp.2 x h hx
      refine ⟨y,push_pattern hp x y ⟨fun _ => hy,fun _ => h⟩ ?_⟩
      intro i hi
      exact ⟨fun hh => False.elim (hx i hi hh),fun hh => False.elim (hyf i hi hh)⟩
    · obtain ⟨y,hy,hyf⟩ := fresh_match (fun z => ¬ A.E z) (fun z => ¬ C.E z) hm.2 n ρ σ
        (fun i hi => not_congr (hp.1 i hi)) hp.2 x h hx
      refine ⟨y,push_pattern hp x y ⟨fun hh => False.elim (h hh),fun hh => False.elim (hy hh)⟩ ?_⟩
      intro i hi
      exact ⟨fun hh => False.elim (hx i hi hh),fun hh => False.elim (hyf i hi hh)⟩

theorem flat_count_transfer {A C : Reduct} (ha : Flat A) (hc : Flat C) (hm : CountMatch A C) :
    ∀ (f : Form) (n : Nat) (ρ : Nat → A.D) (σ : Nat → C.D), Scoped n f → Pattern A C n ρ σ →
      (SEval (U A) (B A) ρ f ↔ SEval (U C) (B C) σ f) := by
  intro f
  induction f with
  | unary u i => intro n ρ σ hf hp; exact hp.1 i hf
  | binary b i j =>
    intro n ρ σ hf hp
    change i < n ∧ j < n at hf
    change A.R (ρ i) (ρ j) ↔ C.R (σ i) (σ j)
    rw [ha,hc,hp.1 i hf.1,hp.1 j hf.2]
  | equal i j => intro n ρ σ hf hp; exact hp.2 i j hf.1 hf.2
  | bot => intro n ρ σ hf hp; rfl
  | imp f g ihf ihg =>
    intro n ρ σ hf hp
    change Scoped n f ∧ Scoped n g at hf
    change (SEval (U A) (B A) ρ f → SEval (U A) (B A) ρ g) ↔
      (SEval (U C) (B C) σ f → SEval (U C) (B C) σ g)
    have h1 := ihf n ρ σ hf.1 hp
    have h2 := ihg n ρ σ hf.2 hp
    exact ⟨fun h h' => h2.mp (h (h1.mpr h')),fun h h' => h2.mpr (h (h1.mp h'))⟩
  | all f ih =>
    intro n ρ σ hf hp
    change Scoped (n+1) f at hf
    change (∀ x, SEval (U A) (B A) (push x ρ) f) ↔
      (∀ y, SEval (U C) (B C) (push y σ) f)
    constructor
    · intro h y
      obtain ⟨x,hx⟩ := extend_count_pattern (pattern_symm hp) (countMatch_symm hm) y
      exact (ih (n+1) (push x ρ) (push y σ) hf (pattern_symm hx)).mp (h x)
    · intro h x
      obtain ⟨y,hy⟩ := extend_count_pattern hp hm x
      exact (ih (n+1) (push x ρ) (push y σ) hf hy).mpr (h y)

theorem counts_iff_sentences (A C : Reduct) : CountMatch A C ↔
    (∀ n, Sat A (countF n) ↔ Sat C (countF n)) ∧
    (∀ n, Sat A (receiverCountF n) ↔ Sat C (receiverCountF n)) := by
  constructor
  · intro h
    exact ⟨fun n => (count_sat A n).trans ((count_embedding A n).trans
      ((h.1 n).trans ((count_embedding C n).symm.trans (count_sat C n).symm))),
      fun n => (receiver_count_sat A n).trans ((count_embedding (recolour A) n).trans
      ((h.2 n).trans ((count_embedding (recolour C) n).symm.trans (receiver_count_sat C n).symm)))⟩
  · intro h
    exact ⟨fun n => (count_embedding A n).symm.trans ((count_sat A n).symm.trans
      ((h.1 n).trans ((count_sat C n).trans (count_embedding C n)))),
      fun n => (count_embedding (recolour A) n).symm.trans ((receiver_count_sat A n).symm.trans
      ((h.2 n).trans ((receiver_count_sat C n).trans (count_embedding (recolour C) n))))⟩

theorem elemEq_countMatch {A C : Reduct} (h : ElemEq A C) : CountMatch A C :=
  (counts_iff_sentences A C).mpr ⟨fun n => h _ (count_scoped n),fun n => h _ (receiver_count_scoped n)⟩

theorem flat_elemEq_iff_counts {A C : Reduct} (ha : Flat A) (hc : Flat C) :
    ElemEq A C ↔ CountMatch A C := by
  constructor
  · exact elemEq_countMatch
  · intro h f hf
    obtain ⟨a⟩ := A.inhabited
    obtain ⟨c⟩ := C.inhabited
    exact ⟨fun hs σ => (flat_count_transfer ha hc h f 0 (fun _ => a) σ hf (pattern_zero A C _ _)).mp (hs _),
      fun hs ρ => (flat_count_transfer ha hc h f 0 ρ (fun _ => c) hf (pattern_zero A C _ _)).mpr (hs _)⟩

end OIT.UnifiedMetaphysicsPhase24

/- Phase XXV: elementary embeddings and model completeness on the rich flat class. -/
namespace OIT.UnifiedMetaphysicsPhase25
open OIT.StructuralIndiscernibilityAudit (SEval Scoped)
open OIT.UnifiedMetaphysicsPhase17
open OIT.UnifiedMetaphysicsPhase21 (Pattern Rich)
open OIT.UnifiedMetaphysicsPhase22 (RichFlatTheory rich_flat_models_iff)
open OIT.UnifiedMetaphysicsPhase24

def Embedding {A C : Reduct} (e : A.D → C.D) : Prop :=
  Function.Injective e ∧ (∀ x, A.E x ↔ C.E (e x)) ∧ (∀ x y, A.R x y ↔ C.R (e x) (e y))

def Elementary {A C : Reduct} (e : A.D → C.D) : Prop :=
  ∀ f n ρ, Scoped n f → (SEval (U A) (B A) ρ f ↔ SEval (U C) (B C) (fun i => e (ρ i)) f)

theorem elementary_embedding {A C : Reduct} {e : A.D → C.D} (h : Elementary e) : Embedding e := by
  refine ⟨?_,?_,?_⟩
  · intro x y hxy
    let ρ : Nat → A.D := fun i => if i = 0 then x else y
    have ht := h (.equal 0 1) 2 ρ (by simp [Scoped])
    change (ρ 0 = ρ 1) ↔ (e (ρ 0) = e (ρ 1)) at ht
    have hh := ht.mpr (by simpa [ρ] using hxy)
    simpa [ρ] using hh
  · intro x
    exact h (.unary () 0) 1 (fun _ => x) (by simp [Scoped])
  · intro x y
    let ρ : Nat → A.D := fun i => if i = 0 then x else y
    have ht := h (.binary () 0 1) 2 ρ (by simp [Scoped])
    change (A.R (ρ 0) (ρ 1)) ↔ C.R (e (ρ 0)) (e (ρ 1)) at ht
    simpa [ρ] using ht

theorem elementary_elemEq {A C : Reduct} {e : A.D → C.D} (h : Elementary e) : ElemEq A C := by
  intro f hf
  obtain ⟨a⟩ := A.inhabited
  constructor
  · intro hs σ
    exact (sentence_agree C f hf _ σ).mp ((h f 0 (fun _ => a) hf).mp (hs _))
  · intro hs ρ
    exact (h f 0 ρ hf).mpr (hs _)

theorem flat_embedding_of_colour {A C : Reduct} (ha : Flat A) (hc : Flat C) (e : A.D → C.D)
    (hi : Function.Injective e) (he : ∀ x, A.E x ↔ C.E (e x)) : Embedding e := by
  refine ⟨hi,he,?_⟩
  intro x y
  rw [ha,hc,he x,he y]

theorem flat_elementary_iff {A C : Reduct} (ha : Flat A) (hc : Flat C) (e : A.D → C.D) :
    Elementary e ↔ Embedding e ∧ CountMatch A C := by
  constructor
  · intro h
    exact ⟨elementary_embedding h,elemEq_countMatch (elementary_elemEq h)⟩
  · rintro ⟨he,hm⟩ f n ρ hf
    apply flat_count_transfer ha hc hm f n ρ _ hf
    exact ⟨fun i _ => he.2.1 (ρ i),fun i j _ _ => ⟨fun h => congrArg e h,fun h => he.1 h⟩⟩

def ModelComplete (T : Theory) : Prop :=
  ∀ A C, Models T A → Models T C → ∀ e : A.D → C.D, Embedding e → Elementary e

theorem rich_flat_model_complete : ModelComplete RichFlatTheory := by
  intro A C hA hC e he f n ρ hf
  obtain ⟨ha,hra⟩ := (rich_flat_models_iff A).mp hA
  obtain ⟨hc,hrc⟩ := (rich_flat_models_iff C).mp hC
  exact OIT.UnifiedMetaphysicsPhase21.flat_formula_transfer ha hc hra hrc f n ρ _ hf
    ⟨fun i _ => he.2.1 (ρ i),fun i j _ _ => ⟨fun h => congrArg e h,fun h => he.1 h⟩⟩

end OIT.UnifiedMetaphysicsPhase25

/- Phase XXVI: explicit executable decision and quantifier elimination on the
   rich flat fragment. No oracle for truth in an infinite domain is used. -/
namespace OIT.UnifiedMetaphysicsPhase26
open OIT.DyadicV4 (push)
open OIT.StructuralIndiscernibilityAudit (SEval Scoped)
open OIT.UnifiedMetaphysicsPhase17
open OIT.UnifiedMetaphysicsPhase21 (Pattern Rich pattern_zero pattern_symm push_pattern flat_formula_transfer)
open OIT.UnifiedMetaphysicsPhase22 (RichFlatTheory rich_flat_models_iff)
open OIT.UnifiedMetaphysicsPhase23 (atoms atoms_pure_scoped atoms_agree_iff_pattern State Truth truth_neg truth_and truth_or)

def numModel : Reduct := ⟨Nat,⟨0⟩,fun x => x % 2 = 0,fun x y => x % 2 = 0 ∧ y % 2 ≠ 0⟩

theorem num_flat : Flat numModel := fun _ _ => Iff.rfl

theorem num_rich : Rich numModel := by
  constructor
  · apply Infinite.of_injective (fun n : Nat => (⟨2*n,by change (2*n)%2 = 0; omega⟩ : {x : numModel.D // numModel.E x}))
    intro a b h
    have he : 2*a = 2*b := congrArg Subtype.val h
    omega
  · apply Infinite.of_injective (fun n : Nat => (⟨2*n+1,by change (2*n+1)%2 ≠ 0; omega⟩ : {x : numModel.D // ¬ numModel.E x}))
    intro a b h
    have he : 2*a+1 = 2*b+1 := congrArg Subtype.val h
    omega

theorem num_models : Models RichFlatTheory numModel := (rich_flat_models_iff _).mpr ⟨num_flat,num_rich⟩

def bound (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => bound ρ n + ρ n

theorem prefix_le_bound (ρ : Nat → Nat) (n : Nat) : ∀ i, i < n → ρ i ≤ bound ρ n := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    change ρ i ≤ bound ρ n + ρ n
    by_cases h : i = n
    · subst i; omega
    · have h' := ih i (by omega)
      omega

def freshEven (ρ : Nat → Nat) (n : Nat) : Nat := 2*(bound ρ n+1)
def freshOdd (ρ : Nat → Nat) (n : Nat) : Nat := 2*(bound ρ n+1)+1

theorem fresh_even_colour (ρ : Nat → Nat) (n : Nat) : numModel.E (freshEven ρ n) := by
  change (2*(bound ρ n+1)) % 2 = 0
  omega

theorem fresh_odd_colour (ρ : Nat → Nat) (n : Nat) : ¬ numModel.E (freshOdd ρ n) := by
  change (2*(bound ρ n+1)+1) % 2 ≠ 0
  omega

theorem fresh_even_new (ρ : Nat → Nat) (n i : Nat) (hi : i < n) : freshEven ρ n ≠ ρ i := by
  have h := prefix_le_bound ρ n i hi
  unfold freshEven
  omega

theorem fresh_odd_new (ρ : Nat → Nat) (n i : Nat) (hi : i < n) : freshOdd ρ n ≠ ρ i := by
  have h := prefix_le_bound ρ n i hi
  unfold freshOdd
  omega

def samples (n : Nat) (ρ : Nat → Nat) : List Nat :=
  (List.range n).map ρ ++ [freshEven ρ n,freshOdd ρ n]

theorem sample_cover {A : Reduct} {n : Nat} {ρ : Nat → A.D} {σ : Nat → Nat}
    (h : Pattern A numModel n ρ σ) (x : A.D) :
    ∃ y, y ∈ samples n σ ∧ Pattern A numModel (n+1) (push x ρ) (push y σ) := by
  classical
  by_cases hold : ∃ i, i < n ∧ x = ρ i
  · obtain ⟨i,hi,rfl⟩ := hold
    refine ⟨σ i,?_,push_pattern h (ρ i) (σ i) (h.1 i hi) (fun j hj => h.2 i j hi hj)⟩
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩))
  · have hx : ∀ i, i < n → x ≠ ρ i := fun i hi he => hold ⟨i,hi,he⟩
    by_cases he : A.E x
    · refine ⟨freshEven σ n,by simp [samples],push_pattern h x _ ⟨fun _ => fresh_even_colour σ n,fun _ => he⟩ ?_⟩
      intro i hi
      exact ⟨fun hh => False.elim (hx i hi hh),fun hh => False.elim (fresh_even_new σ n i hi hh)⟩
    · refine ⟨freshOdd σ n,by simp [samples],push_pattern h x _ ⟨fun hh => False.elim (he hh),
        fun hh => False.elim (fresh_odd_colour σ n hh)⟩ ?_⟩
      intro i hi
      exact ⟨fun hh => False.elim (hx i hi hh),fun hh => False.elim (fresh_odd_new σ n i hi hh)⟩

-- Structural recursion on syntax. The universal case evaluates only n+2
-- representatives of the possible extensions of the current equality pattern.
def evalBool : Form → Nat → (Nat → Nat) → Bool
  | .unary _ i, _, ρ => decide (ρ i % 2 = 0)
  | .binary _ i j, _, ρ => decide (ρ i % 2 = 0) && decide (ρ j % 2 ≠ 0)
  | .equal i j, _, ρ => decide (ρ i = ρ j)
  | .bot, _, _ => false
  | .imp f g, n, ρ => !(evalBool f n ρ) || evalBool g n ρ
  | .all f, n, ρ => (samples n ρ).all (fun x => evalBool f (n+1) (push x ρ))

theorem bool_all_iff {X : Type} (l : List X) (p : X → Bool) :
    l.all p = true ↔ ∀ x, x ∈ l → p x = true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.all,ih] <;> tauto

theorem evalBool_correct (f : Form) : ∀ n ρ, Scoped n f →
    (evalBool f n ρ = true ↔ SEval (U numModel) (B numModel) ρ f) := by
  induction f with
  | unary u i => intro n ρ hf; simp [evalBool,SEval,U,numModel]
  | binary b i j => intro n ρ hf; simp [evalBool,SEval,B,numModel]
  | equal i j => intro n ρ hf; simp [evalBool,SEval] <;> rfl
  | bot => intro n ρ hf; simp [evalBool,SEval]
  | imp f g ihf ihg =>
    intro n ρ hf
    change Scoped n f ∧ Scoped n g at hf
    have h1 := ihf n ρ hf.1
    have h2 := ihg n ρ hf.2
    change (!(evalBool f n ρ) || evalBool g n ρ) = true ↔
      (SEval (U numModel) (B numModel) ρ f → SEval (U numModel) (B numModel) ρ g)
    cases hF : evalBool f n ρ <;> cases hG : evalBool g n ρ <;> simp [hF,hG] at h1 h2 ⊢ <;> tauto
  | all f ih =>
    intro n ρ hf
    change Scoped (n+1) f at hf
    change (samples n ρ).all (fun x => evalBool f (n+1) (push x ρ)) = true ↔
      ∀ x, SEval (U numModel) (B numModel) (push x ρ) f
    rw [bool_all_iff]
    constructor
    · intro h x
      have hp : Pattern numModel numModel n ρ ρ := ⟨fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
      obtain ⟨y,hy,hpat⟩ := sample_cover hp x
      exact (flat_formula_transfer num_flat num_flat num_rich num_rich f (n+1) _ _ hf hpat).mpr
        ((ih (n+1) (push y ρ) hf).mp (h y hy))
    · intro h x hx
      exact (ih (n+1) (push x ρ) hf).mpr (h x)

def decideSentence (f : Form) : Bool := evalBool f 0 (fun _ => (0 : Nat))

theorem rich_sentence_decider (f : Form) (hf : Scoped 0 f) :
    decideSentence f = true ↔ ∀ A, Models RichFlatTheory A → Sat A f := by
  have he := evalBool_correct f 0 (fun _ => (0 : Nat)) hf
  constructor
  · intro h A hA ρ
    obtain ⟨ha,hr⟩ := (rich_flat_models_iff A).mp hA
    exact (flat_formula_transfer num_flat ha num_rich hr f 0 (fun _ => (0 : Nat)) ρ hf
      (pattern_zero numModel A _ _)).mp (he.mp h)
  · intro h
    exact he.mpr (h numModel num_models _)

theorem rich_sentence_satisfiability_decider (f : Form) (hf : Scoped 0 f) :
    decideSentence f = true ↔ ∃ A, Models RichFlatTheory A ∧ Sat A f := by
  constructor
  · intro h
    exact ⟨numModel,num_models,(rich_sentence_decider f hf).mp h numModel num_models⟩
  · rintro ⟨A,hA,hs⟩
    obtain ⟨ha,hr⟩ := (rich_flat_models_iff A).mp hA
    obtain ⟨a⟩ := A.inhabited
    apply (evalBool_correct f 0 (fun _ => (0 : Nat)) hf).mpr
    exact (flat_formula_transfer ha num_flat hr num_rich f 0 (fun _ => a) (fun _ => (0 : Nat)) hf
      (pattern_zero A numModel _ _)).mp (hs _)

-- Finite, effective representatives of all n-variable patterns.
def envs : Nat → List (Nat → Nat)
  | 0 => [fun _ => 0]
  | n+1 => (envs n).flatMap (fun ρ => (samples n ρ).map (fun x => push x ρ))

theorem envs_cover (A : Reduct) (n : Nat) : ∀ ρ : Nat → A.D,
    ∃ σ, σ ∈ envs n ∧ Pattern A numModel n ρ σ := by
  induction n with
  | zero => intro ρ; exact ⟨fun _ => 0,by simp [envs],pattern_zero A numModel _ _⟩
  | succ n ih =>
    intro ρ
    obtain ⟨σ,hs,hp⟩ := ih (fun i => ρ (i+1))
    obtain ⟨y,hy,hpat⟩ := sample_cover hp (ρ 0)
    have hr : push (ρ 0) (fun i => ρ (i+1)) = ρ := by
      funext i
      cases i <;> rfl
    rw [hr] at hpat
    exact ⟨push y σ,List.mem_flatMap.mpr ⟨σ,hs,List.mem_map.mpr ⟨y,hy,rfl⟩⟩,hpat⟩

-- A conjunction of signed atoms describing the representative assignment.
def clause (n : Nat) (ρ : Nat → Nat) : List Form → Form
  | [] => .imp .bot .bot
  | a :: l => andF (if evalBool a n ρ then a else negF a) (clause n ρ l)

theorem clause_spec (A : Reduct) (n : Nat) (ρ : Nat → A.D) (σ : Nat → Nat) (l : List Form)
    (hl : ∀ a, a ∈ l → OIT.UnifiedMetaphysicsPhase23.Pure a ∧ Scoped n a) :
    OIT.UnifiedMetaphysicsPhase23.Pure (clause n σ l) ∧ Scoped n (clause n σ l) ∧
    (SEval (U A) (B A) ρ (clause n σ l) ↔
      ∀ a, a ∈ l → (SEval (U A) (B A) ρ a ↔ SEval (U numModel) (B numModel) σ a)) := by
  classical
  induction l with
  | nil => simp [clause,OIT.UnifiedMetaphysicsPhase23.Pure,Scoped,SEval]
  | cons a l ih =>
    have ha := hl a (by simp)
    obtain ⟨hp,hs,he⟩ := ih (fun b hb => hl b (List.mem_cons_of_mem a hb))
    have hval := evalBool_correct a n σ ha.2
    cases h : evalBool a n σ with
    | false =>
      have hn : ¬ SEval (U numModel) (B numModel) σ a := fun hh => by simpa [h] using hval.mpr hh
      refine ⟨?_,?_,?_⟩
      · simp [clause,h,andF,negF,OIT.UnifiedMetaphysicsPhase23.Pure,ha.1,hp]
      · simp [clause,h,andF,negF,Scoped,ha.2,hs]
      · rw [show clause n σ (a :: l) = andF (negF a) (clause n σ l) by simp [clause,h],eval_and,eval_neg,he]
        constructor
        · rintro ⟨hna,hl'⟩ b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ⟨fun hh => False.elim (hna hh),fun hh => False.elim (hn hh)⟩
          · exact hl' b hb
        · intro hh
          exact ⟨fun hna => hn ((hh a (by simp)).mp hna),fun b hb => hh b (List.mem_cons_of_mem a hb)⟩
    | true =>
      have ht : SEval (U numModel) (B numModel) σ a := hval.mp h
      refine ⟨?_,?_,?_⟩
      · simp [clause,h,andF,negF,OIT.UnifiedMetaphysicsPhase23.Pure,ha.1,hp]
      · simp [clause,h,andF,negF,Scoped,ha.2,hs]
      · rw [show clause n σ (a :: l) = andF a (clause n σ l) by simp [clause,h],eval_and,he]
        constructor
        · rintro ⟨haa,hl'⟩ b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact ⟨fun _ => ht,fun _ => haa⟩
          · exact hl' b hb
        · intro hh
          exact ⟨(hh a (by simp)).mpr ht,fun b hb => hh b (List.mem_cons_of_mem a hb)⟩

-- Disjoin exactly the representative patterns satisfying the input formula.
def synth (f : Form) (n : Nat) : List (Nat → Nat) → Form
  | [] => .bot
  | σ :: l => if evalBool f n σ then orF (clause n σ (atoms n)) (synth f n l) else synth f n l

theorem synth_spec (A : Reduct) (f : Form) (n : Nat) (ρ : Nat → A.D) (l : List (Nat → Nat)) :
    OIT.UnifiedMetaphysicsPhase23.Pure (synth f n l) ∧ Scoped n (synth f n l) ∧
    (SEval (U A) (B A) ρ (synth f n l) ↔
      ∃ σ, σ ∈ l ∧ evalBool f n σ = true ∧ Pattern A numModel n ρ σ) := by
  classical
  induction l with
  | nil => simp [synth,OIT.UnifiedMetaphysicsPhase23.Pure,Scoped,SEval]
  | cons σ l ih =>
    obtain ⟨hp,hs,he⟩ := ih
    obtain ⟨hcp,hcs,hce⟩ := clause_spec A n ρ σ (atoms n) (fun _ h => atoms_pure_scoped h)
    have hpat : SEval (U A) (B A) ρ (clause n σ (atoms n)) ↔ Pattern A numModel n ρ σ :=
      hce.trans (atoms_agree_iff_pattern ⟨A,ρ⟩ ⟨numModel,σ⟩ n)
    cases h : evalBool f n σ with
    | false =>
      refine ⟨by simpa [synth,h] using hp,by simpa [synth,h] using hs,?_⟩
      rw [show synth f n (σ :: l) = synth f n l by simp [synth,h],he]
      constructor
      · rintro ⟨τ,hm,ht,hp'⟩; exact ⟨τ,List.mem_cons_of_mem σ hm,ht,hp'⟩
      · rintro ⟨τ,hm,ht,hp'⟩
        rcases List.mem_cons.mp hm with rfl | hm
        · simp [h] at ht
        · exact ⟨τ,hm,ht,hp'⟩
    | true =>
      refine ⟨by simp [synth,h,orF,negF,OIT.UnifiedMetaphysicsPhase23.Pure,hcp,hp],by simp [synth,h,orF,negF,Scoped,hcs,hs],?_⟩
      rw [show synth f n (σ :: l) = orF (clause n σ (atoms n)) (synth f n l) by simp [synth,h],eval_or,hpat,he]
      constructor
      · rintro (hp' | ⟨τ,hm,ht,hp'⟩)
        · exact ⟨σ,by simp,h,hp'⟩
        · exact ⟨τ,List.mem_cons_of_mem σ hm,ht,hp'⟩
      · rintro ⟨τ,hm,ht,hp'⟩
        rcases List.mem_cons.mp hm with rfl | hm
        · exact Or.inl hp'
        · exact Or.inr ⟨τ,hm,ht,hp'⟩

def eliminate (f : Form) (n : Nat) : Form := synth f n (envs n)

theorem effective_elimination (f : Form) (n : Nat) (hf : Scoped n f) :
    OIT.UnifiedMetaphysicsPhase23.Pure (eliminate f n) ∧ Scoped n (eliminate f n) ∧
    ∀ A, Models RichFlatTheory A → ∀ ρ,
      (SEval (U A) (B A) ρ f ↔ SEval (U A) (B A) ρ (eliminate f n)) := by
  obtain ⟨hp,hs,_⟩ := synth_spec numModel f n (fun _ => (0 : Nat)) (envs n)
  refine ⟨hp,hs,?_⟩
  intro A hA ρ
  obtain ⟨ha,hr⟩ := (rich_flat_models_iff A).mp hA
  have he := (synth_spec A f n ρ (envs n)).2.2
  change SEval (U A) (B A) ρ f ↔ SEval (U A) (B A) ρ (synth f n (envs n))
  rw [he]
  constructor
  · intro ht
    obtain ⟨σ,hm,hpat⟩ := envs_cover A n ρ
    exact ⟨σ,hm,(evalBool_correct f n σ hf).mpr
      ((flat_formula_transfer ha num_flat hr num_rich f n ρ σ hf hpat).mp ht),hpat⟩
  · rintro ⟨σ,_,ht,hpat⟩
    exact (flat_formula_transfer ha num_flat hr num_rich f n ρ σ hf hpat).mpr ((evalBool_correct f n σ hf).mp ht)

end OIT.UnifiedMetaphysicsPhase26

/- Phase XXVII: least sufficient bridges in the semantic implication order.
   This is a logical minimum, NOT an independently justified explanatory
   premise. All justification claims remain outside the consequence test. -/
namespace OIT.UnifiedMetaphysicsPhase27
open OIT
open OIT.UnifiedMetaphysicsPhase17
open OIT.StructuralIndiscernibilityAudit (Scoped)

def RelStrength (G p q : Model → Prop) : Prop := ∀ m, G m → p m → q m

def AdmissibleBridge (G p target : Model → Prop) : Prop :=
  (∃ m, G m ∧ p m) ∧ Entails (fun m => G m ∧ p m) target

theorem strength_refl (G p : Model → Prop) : RelStrength G p p := fun _ _ h => h

theorem strength_trans (G p q r : Model → Prop) (h : RelStrength G p q)
    (k : RelStrength G q r) : RelStrength G p r := fun m hg hp => k m hg (h m hg hp)

theorem sufficient_iff_strength (G p target : Model → Prop) :
    Entails (fun m => G m ∧ p m) target ↔ RelStrength G p target :=
  ⟨fun h m hg hp => h m ⟨hg,hp⟩,fun h m hp => h m hp.1 hp.2⟩

theorem admissible_target_least (G target : Model → Prop) (h : ∃ m, G m ∧ target m) :
    AdmissibleBridge G target target ∧
    ∀ p, AdmissibleBridge G p target → RelStrength G p target :=
  ⟨⟨h,fun _ hm => hm.2⟩,fun _ hp => (sufficient_iff_strength _ _ _).mp hp.2⟩

theorem bridge_if_equivalent (G p q target : Model → Prop)
    (hp : RelStrength G p q) (hq : RelStrength G q p) :
    AdmissibleBridge G p target ↔ AdmissibleBridge G q target := by
  constructor
  · rintro ⟨⟨m,hg,hm⟩,ht⟩
    exact ⟨⟨m,hg,hp m hg hm⟩,fun n hn => ht n ⟨hn.1,hq n hn.1 hn.2⟩⟩
  · rintro ⟨⟨m,hg,hm⟩,ht⟩
    exact ⟨⟨m,hg,hq m hg hm⟩,fun n hn => ht n ⟨hn.1,hp n hn.1 hn.2⟩⟩

theorem indeterminate_iff_two_witnesses (G target : Model → Prop) :
    Indeterminate G target ↔
      (∃ m, G m ∧ target m) ∧ (∃ m, G m ∧ ¬ target m) := by
  classical
  constructor
  · intro h
    constructor
    · by_contra hn
      apply h.2
      intro m hg ht
      exact hn ⟨m,hg,ht⟩
    · by_contra hn
      apply h.1
      intro m hg
      by_contra ht
      exact hn ⟨m,hg,ht⟩
  · rintro ⟨⟨a,ha,hta⟩,⟨b,hb,htb⟩⟩
    exact ⟨fun h => htb (h b hb),fun h => h a ha hta⟩

theorem independent_target_least_but_not_base (G target : Model → Prop)
    (h : Indeterminate G target) :
    AdmissibleBridge G target target ∧ (∀ p, AdmissibleBridge G p target → RelStrength G p target) ∧
    ¬ Entails G target ∧ ¬ Entails G (fun m => ¬ target m) := by
  obtain ⟨hp,_⟩ := (indeterminate_iff_two_witnesses G target).mp h
  exact ⟨(admissible_target_least G target hp).1,(admissible_target_least G target hp).2,h.1,h.2⟩

-- The four-way test on closed first-order sentences, with a consistency guard.
def Positive (T : Theory) (f : Form) : Prop := ∃ A, Models T A ∧ Sat A f
def Negative (T : Theory) (f : Form) : Prop := ∃ A, Models T A ∧ ¬ Sat A f
def Consequence (T : Theory) (f : Form) : Prop := ∀ A, Models T A → Sat A f

theorem positive_extension (T : Theory) (f : Form) :
    Positive T f ↔ Satisfiable (fun g => T g ∨ g = f) := by
  constructor
  · rintro ⟨A,hA,hf⟩
    refine ⟨A,?_⟩
    intro g h
    rcases h with h | rfl
    · exact hA g h
    · exact hf
  · rintro ⟨A,hA⟩
    exact ⟨A,fun g hg => hA g (Or.inl hg),hA f (Or.inr rfl)⟩

theorem negative_extension (T : Theory) (f : Form) (hf : Scoped 0 f) :
    Negative T f ↔ Satisfiable (fun g => T g ∨ g = negF f) := by
  constructor
  · rintro ⟨A,hA,hn⟩
    exact (positive_extension T (negF f)).mp ⟨A,hA,(sat_neg_iff A f hf).mpr hn⟩
  · intro h
    obtain ⟨A,hA,hn⟩ := (positive_extension T (negF f)).mpr h
    exact ⟨A,hA,(sat_neg_iff A f hf).mp hn⟩

theorem consequence_iff_no_negative (T : Theory) (f : Form) : Consequence T f ↔ ¬ Negative T f := by
  classical
  constructor
  · rintro h ⟨A,hA,hn⟩; exact hn (h A hA)
  · intro h A hA
    by_contra hn
    exact h ⟨A,hA,hn⟩

theorem neg_consequence_iff_no_positive (T : Theory) (f : Form) (hf : Scoped 0 f) :
    Consequence T (negF f) ↔ ¬ Positive T f := by
  constructor
  · rintro h ⟨A,hA,hf'⟩
    exact (sat_neg_iff A f hf).mp (h A hA) hf'
  · intro h A hA
    exact (sat_neg_iff A f hf).mpr (fun hh => h ⟨A,hA,hh⟩)

theorem consistency_iff_witness (T : Theory) (f : Form) : Satisfiable T ↔ Positive T f ∨ Negative T f := by
  classical
  constructor
  · rintro ⟨A,hA⟩
    by_cases h : Sat A f
    · exact Or.inl ⟨A,hA,h⟩
    · exact Or.inr ⟨A,hA,h⟩
  · rintro (⟨A,hA,_⟩ | ⟨A,hA,_⟩) <;> exact ⟨A,hA⟩

theorem neither_witness_iff_inconsistent (T : Theory) (f : Form) :
    (¬ Positive T f ∧ ¬ Negative T f) ↔ ¬ Satisfiable T := by
  rw [consistency_iff_witness T f]
  tauto

theorem both_witnesses_iff_undetermined (T : Theory) (f : Form) (hf : Scoped 0 f) :
    Positive T f ∧ Negative T f ↔ ¬ Consequence T f ∧ ¬ Consequence T (negF f) := by
  classical
  rw [consequence_iff_no_negative,neg_consequence_iff_no_positive T f hf]
  tauto

theorem four_way (T : Theory) (f : Form) :
    (Positive T f ∧ ¬ Negative T f) ∨ (¬ Positive T f ∧ Negative T f) ∨
    (Positive T f ∧ Negative T f) ∨ (¬ Positive T f ∧ ¬ Negative T f) := by
  classical
  by_cases hp : Positive T f <;> by_cases hn : Negative T f <;> tauto

end OIT.UnifiedMetaphysicsPhase27

/- Phase XXVIII: central results expressed as a compact public interface. -/
namespace OIT.UnifiedMetaphysicsPhase28
open OIT
open OIT.StructuralIndiscernibilityAudit (Scoped SEval)
open OIT.UnifiedMetaphysicsPhase17
open OIT.UnifiedMetaphysicsPhase21 (CategoricalAt flatPair Rich)
open OIT.UnifiedMetaphysicsPhase22 (RichFlatTheory)
open OIT.UnifiedMetaphysicsPhase23 (Pure)
open OIT.UnifiedMetaphysicsPhase24 (CountMatch flat_elemEq_iff_counts)
open OIT.UnifiedMetaphysicsPhase25 (ModelComplete rich_flat_model_complete)
open OIT.UnifiedMetaphysicsPhase26 (decideSentence eliminate rich_sentence_decider effective_elimination)
open OIT.UnifiedMetaphysicsPhase27 (Positive Negative Consequence)

theorem core_indeterminacy : OIT.Indeterminate Basis Omega ∧ OIT.Indeterminate Basis Phi :=
  ⟨lemma1_omega,lemma1_phi⟩

theorem common_uniqueness_gap : Positive TCommon oneF ∧ Negative TCommon oneF :=
  ⟨⟨canonical Unit,common_single_model,(one_sat _).mpr canonical_one⟩,
   ⟨canonical Bool,common_twin_model,fun h => two_not_one canonical_two ((one_sat _).mp h)⟩⟩

theorem rich_flat_positive_control : Satisfiable RichFlatTheory ∧ SemComplete RichFlatTheory ∧
    CategoricalAt RichFlatTheory Cardinal.aleph0 ∧ ModelComplete RichFlatTheory :=
  ⟨OIT.UnifiedMetaphysicsPhase22.rich_flat_satisfiable,
   OIT.UnifiedMetaphysicsPhase22.rich_flat_complete,
   OIT.UnifiedMetaphysicsPhase22.rich_flat_countable_categorical,rich_flat_model_complete⟩

theorem rich_flat_effective_control (f : Form) (hf : Scoped 0 f) :
    (decideSentence f = true ↔ Consequence RichFlatTheory f) ∧
    (decideSentence f = true ↔ Positive RichFlatTheory f) :=
  ⟨rich_sentence_decider f hf,OIT.UnifiedMetaphysicsPhase26.rich_sentence_satisfiability_decider f hf⟩

theorem flat_classification (A C : Reduct) (ha : Flat A) (hc : Flat C) :
    ElemEq A C ↔ CountMatch A C := flat_elemEq_iff_counts ha hc

theorem rich_normal_form (f : Form) (n : Nat) (hf : Scoped n f) :
    Pure (eliminate f n) ∧ Scoped n (eliminate f n) ∧
    ∀ A, Models RichFlatTheory A → ∀ ρ,
      (SEval (U A) (B A) ρ f ↔ SEval (U A) (B A) ρ (eliminate f n)) := effective_elimination f n hf

end OIT.UnifiedMetaphysicsPhase28

/- Phase XXIX: final boundary audit. This theorem bundle does not claim
   philosophical adequacy of a translation, empirical truth, originality,
   or that all of metaphysics is captured by the formal language. -/
namespace OIT.UnifiedMetaphysicsPhase29
open OIT
open OIT.StructuralIndiscernibilityAudit (Scoped)
open OIT.UnifiedMetaphysicsPhase17
open OIT.UnifiedMetaphysicsPhase21 (CategoricalAt flatPair)
open OIT.UnifiedMetaphysicsPhase22 (RichFlatTheory)
open OIT.UnifiedMetaphysicsPhase25 (ModelComplete)
open OIT.UnifiedMetaphysicsPhase26 (decideSentence)
open OIT.UnifiedMetaphysicsPhase27 (Positive Negative Consequence AdmissibleBridge RelStrength)
open OIT.UnifiedMetaphysicsPhase28

-- Undecidability of the broad encoded problem coexists with a verified
-- executable Boolean decision procedure on the explicitly restricted theory.
theorem broad_vs_restricted :
    (¬ ComputablePred OIT.V6.OITSat) ∧ (¬ ComputablePred OIT.V7.OITValid) ∧
    (∀ f : Form, Scoped 0 f → (decideSentence f = true ↔ Consequence RichFlatTheory f)) :=
  ⟨OIT.V14.oit_sat_undecidable,OIT.V14.oit_valid_undecidable,fun f hf => (rich_flat_effective_control f hf).1⟩

-- Completeness, countable categoricity and model completeness are different
-- properties from categoricity at every infinite cardinality.
theorem model_theoretic_boundary :
    Satisfiable RichFlatTheory ∧ SemComplete RichFlatTheory ∧
    CategoricalAt RichFlatTheory Cardinal.aleph0 ∧ ModelComplete RichFlatTheory ∧
    ¬ CategoricalAt RichFlatTheory (Cardinal.mk (flatPair Nat (∅ : Set Nat)).D) :=
  ⟨rich_flat_positive_control.1,rich_flat_positive_control.2.1,
   rich_flat_positive_control.2.2.1,rich_flat_positive_control.2.2.2,
   OIT.UnifiedMetaphysicsPhase22.rich_flat_complete_countable_not_absolute.2.2⟩

-- An indeterminate target has a least logically sufficient bridge, but
-- the background does not establish the target or its negation.
theorem methodological_boundary (G target : Model → Prop) (h : OIT.Indeterminate G target) :
    AdmissibleBridge G target target ∧ (∀ p, AdmissibleBridge G p target → RelStrength G p target) ∧
    ¬ Entails G target ∧ ¬ Entails G (fun m => ¬ target m) :=
  OIT.UnifiedMetaphysicsPhase27.independent_target_least_but_not_base G target h

theorem final_core_audit :
    OIT.Indeterminate Basis Omega ∧ OIT.Indeterminate Basis Phi ∧
    Positive TCommon oneF ∧ Negative TCommon oneF ∧ ¬ SemComplete TCommon ∧
    (¬ ComputablePred OIT.V6.OITSat) ∧ (¬ ComputablePred OIT.V7.OITValid) ∧
    Satisfiable RichFlatTheory ∧ SemComplete RichFlatTheory ∧ ModelComplete RichFlatTheory :=
  ⟨core_indeterminacy.1,core_indeterminacy.2,common_uniqueness_gap.1,common_uniqueness_gap.2,
   common_not_complete,broad_vs_restricted.1,broad_vs_restricted.2.1,
   rich_flat_positive_control.1,rich_flat_positive_control.2.1,rich_flat_positive_control.2.2.2⟩

end OIT.UnifiedMetaphysicsPhase29

#print axioms OIT.UnifiedMetaphysicsPhase24.sizeMatch_symm
#print axioms OIT.UnifiedMetaphysicsPhase24.countMatch_symm
#print axioms OIT.UnifiedMetaphysicsPhase24.fresh_match
#print axioms OIT.UnifiedMetaphysicsPhase24.extend_count_pattern
#print axioms OIT.UnifiedMetaphysicsPhase24.flat_count_transfer
#print axioms OIT.UnifiedMetaphysicsPhase24.counts_iff_sentences
#print axioms OIT.UnifiedMetaphysicsPhase24.elemEq_countMatch
#print axioms OIT.UnifiedMetaphysicsPhase24.flat_elemEq_iff_counts
#print axioms OIT.UnifiedMetaphysicsPhase25.elementary_embedding
#print axioms OIT.UnifiedMetaphysicsPhase25.elementary_elemEq
#print axioms OIT.UnifiedMetaphysicsPhase25.flat_embedding_of_colour
#print axioms OIT.UnifiedMetaphysicsPhase25.flat_elementary_iff
#print axioms OIT.UnifiedMetaphysicsPhase25.rich_flat_model_complete
#print axioms OIT.UnifiedMetaphysicsPhase26.num_flat
#print axioms OIT.UnifiedMetaphysicsPhase26.num_rich
#print axioms OIT.UnifiedMetaphysicsPhase26.num_models
#print axioms OIT.UnifiedMetaphysicsPhase26.prefix_le_bound
#print axioms OIT.UnifiedMetaphysicsPhase26.fresh_even_colour
#print axioms OIT.UnifiedMetaphysicsPhase26.fresh_odd_colour
#print axioms OIT.UnifiedMetaphysicsPhase26.fresh_even_new
#print axioms OIT.UnifiedMetaphysicsPhase26.fresh_odd_new
#print axioms OIT.UnifiedMetaphysicsPhase26.sample_cover
#print axioms OIT.UnifiedMetaphysicsPhase26.bool_all_iff
#print axioms OIT.UnifiedMetaphysicsPhase26.evalBool_correct
#print axioms OIT.UnifiedMetaphysicsPhase26.rich_sentence_decider
#print axioms OIT.UnifiedMetaphysicsPhase26.rich_sentence_satisfiability_decider
#print axioms OIT.UnifiedMetaphysicsPhase26.envs_cover
#print axioms OIT.UnifiedMetaphysicsPhase26.clause_spec
#print axioms OIT.UnifiedMetaphysicsPhase26.synth_spec
#print axioms OIT.UnifiedMetaphysicsPhase26.effective_elimination
#print axioms OIT.UnifiedMetaphysicsPhase27.strength_refl
#print axioms OIT.UnifiedMetaphysicsPhase27.strength_trans
#print axioms OIT.UnifiedMetaphysicsPhase27.sufficient_iff_strength
#print axioms OIT.UnifiedMetaphysicsPhase27.admissible_target_least
#print axioms OIT.UnifiedMetaphysicsPhase27.bridge_if_equivalent
#print axioms OIT.UnifiedMetaphysicsPhase27.indeterminate_iff_two_witnesses
#print axioms OIT.UnifiedMetaphysicsPhase27.independent_target_least_but_not_base
#print axioms OIT.UnifiedMetaphysicsPhase27.positive_extension
#print axioms OIT.UnifiedMetaphysicsPhase27.negative_extension
#print axioms OIT.UnifiedMetaphysicsPhase27.consequence_iff_no_negative
#print axioms OIT.UnifiedMetaphysicsPhase27.neg_consequence_iff_no_positive
#print axioms OIT.UnifiedMetaphysicsPhase27.consistency_iff_witness
#print axioms OIT.UnifiedMetaphysicsPhase27.neither_witness_iff_inconsistent
#print axioms OIT.UnifiedMetaphysicsPhase27.both_witnesses_iff_undetermined
#print axioms OIT.UnifiedMetaphysicsPhase27.four_way
#print axioms OIT.UnifiedMetaphysicsPhase28.core_indeterminacy
#print axioms OIT.UnifiedMetaphysicsPhase28.common_uniqueness_gap
#print axioms OIT.UnifiedMetaphysicsPhase28.rich_flat_positive_control
#print axioms OIT.UnifiedMetaphysicsPhase28.rich_flat_effective_control
#print axioms OIT.UnifiedMetaphysicsPhase28.flat_classification
#print axioms OIT.UnifiedMetaphysicsPhase28.rich_normal_form
#print axioms OIT.UnifiedMetaphysicsPhase29.broad_vs_restricted
#print axioms OIT.UnifiedMetaphysicsPhase29.model_theoretic_boundary
#print axioms OIT.UnifiedMetaphysicsPhase29.methodological_boundary
#print axioms OIT.UnifiedMetaphysicsPhase29.final_core_audit
#print axioms OIT.UnifiedMetaphysicsPhase26.evalBool
#print axioms OIT.UnifiedMetaphysicsPhase26.eliminate
#eval Lean.versionString

/-! # OIT companion: Kąkol's essence-identity argument

Literature: Tomasz Kąkol, A Formal Analysis of Selected Proofs by Aquinas
for the Uniqueness of God, DOI 10.1515/9783110328974.79;
Is God His Essence?, DOI 10.1007/s11406-013-9485-7.
This is an OIT reconstruction of the relevant premises, not a transcription
of every argument in either paper. The elementary equivalence below is not
claimed as a novel logical result. The comparison with EsseBase is new code
pending Lean checking. Functions here are first-order function symbols in
semantic interpretations; their metaphysical adequacy is not assumed.
-/
namespace OIT.KakolCompanion
open OIT.ThomisticAudit OIT.SimplicityTest

def SelfEssence {X : Type} (E : X → Prop) (e : X → X) : Prop :=
  ∀ x, E x → e x = x

def SharedEssence {X : Type} (E : X → Prop) (e : X → X) : Prop :=
  ∀ x y, E x → E y → e x = e y

def ExactSelf {X : Type} (E : X → Prop) (e : X → X) : Prop :=
  ∀ x, E x ↔ e x = x

def RestrictedInjective {X : Type} (E : X → Prop) (e : X → X) : Prop :=
  ∀ x y, E x → E y → e x = e y → x = y

-- A separate existence function is only a formal proxy, not a theory of being.
def EssenceExistence {X : Type} (E : X → Prop) (e s : X → X) : Prop :=
  ∀ x, E x → e x = s x

theorem exact_implies_self {X : Type} (E : X → Prop) (e : X → X)
    (h : ExactSelf E e) : SelfEssence E e :=
  fun x hx => (h x).mp hx

theorem self_implies_injective {X : Type} (E : X → Prop) (e : X → X)
    (h : SelfEssence E e) : RestrictedInjective E e := by
  intro x y hx hy hxy
  exact (h x hx).symm.trans (hxy.trans (h y hy))

theorem shared_iff_atMostOne (m : OIT.Model) (E : m.D → Prop) (e : m.D → m.D)
    (h : SelfEssence E e) : SharedEssence E e ↔ AtMostOne m E := by
  constructor
  · intro hs x y hx hy
    exact self_implies_injective E e h x y hx hy (hs x y hx hy)
  · intro hu x y hx hy
    exact congrArg e (hu x y hx hy)

theorem atMostOne_iff_exactlyOne (m : OIT.Model) (E : m.D → Prop)
    (hne : ∃ x, E x) : AtMostOne m E ↔ ExactlyOne m E := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := hne
    exact ⟨a,ha,fun y hy => h y a hy ha⟩
  · rintro ⟨a,ha,h⟩ x y hx hy
    exact (h x hx).trans (h y hy).symm

theorem base_shared_iff_unique (m : OIT.Model) (E K : m.D → Prop)
    (P D M L : m.D → m.D → Prop) (e : m.D → m.D)
    (hb : EsseBase m E K P D M L) (h : SelfEssence E e) :
    SharedEssence E e ↔ ExactlyOne m E :=
  (shared_iff_atMostOne m E e h).trans (atMostOne_iff_exactlyOne m E hb.2.2.2.1)

theorem bridge_equivalence (m : OIT.Model) (E K : m.D → Prop)
    (P D M L : m.D → m.D → Prop) (e : m.D → m.D)
    (hb : EsseBase m E K P D M L) (h : SelfEssence E e) :
    SharedEssence E e ↔ Exhaustive m E D M L :=
  (shared_iff_atMostOne m E e h).trans (exhaustiveness_iff m E D M L hb.2.2.2.2.2.2).symm

-- The fixed points are exactly the E-elements, even on the plural model.
def twinEss (x : Fin 3) : Fin 3 := if x = 2 then 0 else x
def starEss (_ : Fin 3) : Fin 3 := 0

theorem twin_exact : ExactSelf twinEsse twinEss := by
  intro x
  change (x ≠ 2) ↔ (if x = 2 then (0 : Fin 3) else x) = x
  by_cases h : x = 2
  · subst x
    decide
  · simp [h]

theorem star_exact : ExactSelf starEsse starEss := by
  intro x
  change x = 0 ↔ (0 : Fin 3) = x
  exact ⟨Eq.symm, Eq.symm⟩

theorem twin_not_shared : ¬ SharedEssence twinEsse twinEss := by
  intro h
  have he := h 0 1 (by decide : (0 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 2)
  exact (by decide : twinEss 0 ≠ twinEss 1) he

theorem star_shared : SharedEssence starEsse starEss := by
  intro x y hx hy
  rfl

theorem twin_shared_without_self :
    SharedEssence twinEsse starEss ∧ ¬ SelfEssence twinEsse starEss := by
  refine ⟨?_, ?_⟩
  · intro x y hx hy; rfl
  · intro h
    exact (by decide : starEss 1 ≠ (1 : Fin 3)) (h 1 (by decide : (1 : Fin 3) ≠ 2))

-- Equality of essence and existence functions is not self-identity.
theorem essence_existence_not_self :
    EssenceExistence twinEsse starEss starEss ∧ ¬ SelfEssence twinEsse starEss :=
  ⟨fun _ _ => rfl, twin_shared_without_self.2⟩

theorem twin_expanded :
    EsseBase twin twinEsse noPotency emptyParts emptyParts emptyParts emptyParts ∧
    ExactSelf twinEsse twinEss ∧ EssenceExistence twinEsse twinEss twinEss ∧
    ¬ SharedEssence twinEsse twinEss ∧ ¬ ExactlyOne twin twinEsse :=
  ⟨twin_esse_base, twin_exact, fun _ _ => rfl, twin_not_shared, twin_not_unique⟩

theorem star_expanded :
    EsseBase star starEsse noPotency emptyParts emptyParts emptyParts emptyParts ∧
    ExactSelf starEsse starEss ∧ EssenceExistence starEsse starEss starEss ∧
    SharedEssence starEsse starEss ∧ ExactlyOne star starEsse :=
  ⟨star_esse_base, star_exact, fun _ _ => rfl, star_shared, star_unique⟩

-- Both signs of uniqueness survive explicit exact self-essence, and even
-- equality with an additional existence-function proxy on all E-elements.
theorem expanded_independence :
    (∃ (m : OIT.Model) (E K : m.D → Prop) (P D M L : m.D → m.D → Prop)
        (e s : m.D → m.D), EsseBase m E K P D M L ∧ ExactSelf E e ∧
        EssenceExistence E e s ∧ ExactlyOne m E) ∧
    (∃ (m : OIT.Model) (E K : m.D → Prop) (P D M L : m.D → m.D → Prop)
        (e s : m.D → m.D), EsseBase m E K P D M L ∧ ExactSelf E e ∧
        EssenceExistence E e s ∧ ¬ ExactlyOne m E) := by
  exact ⟨⟨star, starEsse, noPotency, emptyParts, emptyParts, emptyParts, emptyParts,
      starEss, starEss, star_esse_base, star_exact, fun _ _ => rfl, star_unique⟩,
    ⟨twin, twinEsse, noPotency, emptyParts, emptyParts, emptyParts, emptyParts,
      twinEss, twinEss, twin_esse_base, twin_exact, fun _ _ => rfl, twin_not_unique⟩⟩

end OIT.KakolCompanion

#print axioms OIT.KakolCompanion.exact_implies_self
#print axioms OIT.KakolCompanion.self_implies_injective
#print axioms OIT.KakolCompanion.shared_iff_atMostOne
#print axioms OIT.KakolCompanion.atMostOne_iff_exactlyOne
#print axioms OIT.KakolCompanion.base_shared_iff_unique
#print axioms OIT.KakolCompanion.bridge_equivalence
#print axioms OIT.KakolCompanion.twin_exact
#print axioms OIT.KakolCompanion.star_exact
#print axioms OIT.KakolCompanion.twin_not_shared
#print axioms OIT.KakolCompanion.star_shared
#print axioms OIT.KakolCompanion.twin_shared_without_self
#print axioms OIT.KakolCompanion.essence_existence_not_self
#print axioms OIT.KakolCompanion.twin_expanded
#print axioms OIT.KakolCompanion.star_expanded
#print axioms OIT.KakolCompanion.expanded_independence
#eval Lean.versionString

/- OIT literature companion: temporal reconstruction of Aquinas, ST I.2.3.
   See also SEP, Cosmological Argument (Plantinga/Kenny quantifier objection;
   Haldane's atemporal interpretation). This is not a refutation of the latter.
   Integer arithmetic constructs a model in the metatheory, not a metaphysical
   premise. P is a two-sorted existence-at-time relation. C is a direct
   generation relation, not necessarily essential or sustaining dependence. -/
namespace OIT.ThirdWayCompanion

def IndividuallyAbsent {X T : Type} (P : X → T → Prop) : Prop :=
  ∀ x, ∃ t, ¬ P x t

def EmptyAt {X T : Type} (P : X → T → Prop) (t : T) : Prop :=
  ∀ x, ¬ P x t

def SomeEmpty {X T : Type} (P : X → T → Prop) : Prop :=
  ∃ t, EmptyAt P t

def Occupied {X T : Type} (P : X → T → Prop) (t : T) : Prop :=
  ∃ x, P x t

def Permanent {X T : Type} (P : X → T → Prop) : Prop :=
  ∃ x, ∀ t, P x t

theorem empty_implies_individual {X T : Type} {P : X → T → Prop}
    (h : SomeEmpty P) : IndividuallyAbsent P := by
  obtain ⟨t, ht⟩ := h
  intro x
  exact ⟨t, ht x⟩

theorem individual_iff_no_permanent {X T : Type} (P : X → T → Prop) :
    IndividuallyAbsent P ↔ ¬ Permanent P := by
  classical
  constructor
  · intro h hp
    obtain ⟨x, hx⟩ := hp
    obtain ⟨t, ht⟩ := h x
    exact ht (hx t)
  · intro h x
    by_contra hn
    apply h
    refine ⟨x, ?_⟩
    intro t
    by_contra ht
    exact hn ⟨t, ht⟩

theorem empty_iff_not_occupied {X T : Type} (P : X → T → Prop) (t : T) :
    EmptyAt P t ↔ ¬ Occupied P t := by
  constructor
  · intro h ho
    obtain ⟨x, hx⟩ := ho
    exact h x hx
  · intro h x hx
    exact h ⟨x, hx⟩

-- Finite nonempty interval of existence, with time unbounded in both directions.
def BoundedLife {X : Type} (P : X → Int → Prop) : Prop :=
  ∀ x, ∃ b d : Int, b ≤ d ∧ ∀ t, (P x t ↔ b ≤ t ∧ t ≤ d)

def Birth {X : Type} (P : X → Int → Prop) (x : X) (t : Int) : Prop :=
  P x t ∧ ¬ P x (t - 1)

def Generation {X : Type} (P : X → Int → Prop) (C : X → X → Prop) : Prop :=
  ∀ x t, Birth P x t → ∃ y, y ≠ x ∧ C y x ∧ P y (t - 1) ∧ P y t

def NoFromNothing {X : Type} (P : X → Int → Prop) : Prop :=
  ∀ t u, t ≤ u → EmptyAt P t → EmptyAt P u

def PastEmpty {X : Type} (P : X → Int → Prop) : Prop :=
  ∃ t : Int, t ≤ 0 ∧ EmptyAt P t

def TemporalBase {X : Type} (P : X → Int → Prop) (C : X → X → Prop) : Prop :=
  BoundedLife P ∧ Generation P C ∧ NoFromNothing P ∧ Occupied P 0

theorem bounded_implies_individual {X : Type} {P : X → Int → Prop}
    (h : BoundedLife P) : IndividuallyAbsent P := by
  intro x
  obtain ⟨b, d, hbd, hI⟩ := h x
  refine ⟨b - 1, ?_⟩
  intro hp
  have hh := (hI (b - 1)).mp hp
  omega

theorem bounded_birth {X : Type} {P : X → Int → Prop}
    (h : BoundedLife P) (x : X) : ∃ t, Birth P x t := by
  obtain ⟨b, d, hbd, hI⟩ := h x
  refine ⟨b, (hI b).mpr ⟨le_rfl, hbd⟩, ?_⟩
  intro hp
  have hh := (hI (b - 1)).mp hp
  omega

theorem base_each_has_cause {X : Type} {P : X → Int → Prop} {C : X → X → Prop}
    (h : TemporalBase P C) : ∀ x, ∃ y, y ≠ x ∧ C y x := by
  intro x
  obtain ⟨t, ht⟩ := bounded_birth h.1 x
  obtain ⟨y, hy, hc, _, _⟩ := h.2.1 x t ht
  exact ⟨y, hy, hc⟩

theorem base_no_past_empty {X : Type} {P : X → Int → Prop} {C : X → X → Prop}
    (h : TemporalBase P C) : ¬ PastEmpty P := by
  rintro ⟨t, ht, he⟩
  have he0 := h.2.2.1 t 0 ht he
  obtain ⟨x, hx⟩ := h.2.2.2
  exact he0 x hx

theorem base_no_permanent {X : Type} {P : X → Int → Prop} {C : X → X → Prop}
    (h : TemporalBase P C) : ¬ Permanent P :=
  (individual_iff_no_permanent P).mp (bounded_implies_individual h.1)

-- Both directions of the timeline are occupied; every entity lives two ticks.
def life (x t : Int) : Prop := x ≤ t ∧ t ≤ x + 1

def cause (y x : Int) : Prop := y + 1 = x

theorem life_bounded : BoundedLife life := by
  intro x
  exact ⟨x, x + 1, by omega, fun _ => Iff.rfl⟩

theorem life_birth_iff (x t : Int) : Birth life x t ↔ t = x := by
  unfold Birth life
  omega

theorem life_generation : Generation life cause := by
  intro x t ht
  have htx := (life_birth_iff x t).mp ht
  subst t
  refine ⟨x - 1, ?_, ?_, ?_, ?_⟩
  · omega
  · unfold cause; omega
  · unfold life; omega
  · unfold life; omega

theorem life_occupied (t : Int) : Occupied life t := by
  refine ⟨t, le_rfl, ?_⟩
  omega

theorem life_never_empty : ¬ SomeEmpty life := by
  rintro ⟨t, ht⟩
  exact (empty_iff_not_occupied life t).mp ht (life_occupied t)

theorem life_no_from_nothing : NoFromNothing life := by
  intro t u _ ht
  exact False.elim ((empty_iff_not_occupied life t).mp ht (life_occupied t))

theorem life_base : TemporalBase life cause :=
  ⟨life_bounded, life_generation, life_no_from_nothing, life_occupied 0⟩

theorem life_no_first_cause : ∀ x, ∃ y, y ≠ x ∧ cause y x :=
  base_each_has_cause life_base

theorem life_cause_irrefl (x : Int) : ¬ cause x x := by
  unfold cause
  omega

-- A two-element countermodel establishes the bare quantifier error without arithmetic.
def alternating (x t : Bool) : Prop := x = t

theorem alternating_individual : IndividuallyAbsent alternating := by
  intro x
  cases x
  · exact ⟨true, by simp [alternating]⟩
  · exact ⟨false, by simp [alternating]⟩

theorem alternating_no_empty : ¬ SomeEmpty alternating := by
  rintro ⟨t, ht⟩
  exact ht t rfl

-- A separate model has a last generation and is empty from time 2 onward.
-- This prevents treating future emptiness as equivalent to past emptiness.
def lastLife (x : Nat) (t : Int) : Prop := -(x : Int) ≤ t ∧ t ≤ -(x : Int) + 1

def lastCause (y x : Nat) : Prop := y = x + 1

theorem last_bounded : BoundedLife lastLife := by
  intro x
  exact ⟨-(x : Int), -(x : Int) + 1, by omega, fun _ => Iff.rfl⟩

theorem last_birth_iff (x : Nat) (t : Int) : Birth lastLife x t ↔ t = -(x : Int) := by
  unfold Birth lastLife
  omega

theorem last_generation : Generation lastLife lastCause := by
  intro x t ht
  have htx := (last_birth_iff x t).mp ht
  refine ⟨x + 1, ?_, rfl, ?_, ?_⟩
  · omega
  · unfold lastLife; omega
  · unfold lastLife; omega

theorem last_occupied_iff (t : Int) : Occupied lastLife t ↔ t ≤ 1 := by
  constructor
  · rintro ⟨x, hx⟩
    unfold lastLife at hx
    omega
  · intro ht
    by_cases hn : t ≤ 0
    · refine ⟨(-t).toNat, ?_⟩
      unfold lastLife
      omega
    · refine ⟨0, ?_⟩
      unfold lastLife
      omega

theorem last_no_from_nothing : NoFromNothing lastLife := by
  intro t u htu ht
  apply (empty_iff_not_occupied lastLife u).mpr
  intro hu
  have hu1 := (last_occupied_iff u).mp hu
  have ht1 : t ≤ 1 := by omega
  exact (empty_iff_not_occupied lastLife t).mp ht ((last_occupied_iff t).mpr ht1)

theorem last_base : TemporalBase lastLife lastCause :=
  ⟨last_bounded, last_generation, last_no_from_nothing,
    (last_occupied_iff 0).mpr (by omega)⟩

theorem last_some_empty : SomeEmpty lastLife := by
  refine ⟨2, (empty_iff_not_occupied lastLife 2).mpr ?_⟩
  intro h
  have hh := (last_occupied_iff 2).mp h
  omega

theorem temporal_emptiness_independent :
    (∃ (X : Type) (P : X → Int → Prop) (C : X → X → Prop),
        TemporalBase P C ∧ SomeEmpty P) ∧
    (∃ (X : Type) (P : X → Int → Prop) (C : X → X → Prop),
        TemporalBase P C ∧ ¬ SomeEmpty P) := by
  exact ⟨⟨Nat, lastLife, lastCause, last_base, last_some_empty⟩,
    ⟨Int, life, cause, life_base, life_never_empty⟩⟩

theorem strong_temporal_countermodel :
    TemporalBase life cause ∧ IndividuallyAbsent life ∧ ¬ Permanent life ∧
      ¬ SomeEmpty life ∧ ¬ PastEmpty life ∧ (∀ x, ∃ y, y ≠ x ∧ cause y x) := by
  exact ⟨life_base, bounded_implies_individual life_bounded,
    base_no_permanent life_base, life_never_empty, base_no_past_empty life_base,
    life_no_first_cause⟩

end OIT.ThirdWayCompanion

#print axioms OIT.ThirdWayCompanion.empty_implies_individual
#print axioms OIT.ThirdWayCompanion.individual_iff_no_permanent
#print axioms OIT.ThirdWayCompanion.empty_iff_not_occupied
#print axioms OIT.ThirdWayCompanion.bounded_implies_individual
#print axioms OIT.ThirdWayCompanion.bounded_birth
#print axioms OIT.ThirdWayCompanion.base_each_has_cause
#print axioms OIT.ThirdWayCompanion.base_no_past_empty
#print axioms OIT.ThirdWayCompanion.base_no_permanent
#print axioms OIT.ThirdWayCompanion.life_bounded
#print axioms OIT.ThirdWayCompanion.life_birth_iff
#print axioms OIT.ThirdWayCompanion.life_generation
#print axioms OIT.ThirdWayCompanion.life_occupied
#print axioms OIT.ThirdWayCompanion.life_never_empty
#print axioms OIT.ThirdWayCompanion.life_no_from_nothing
#print axioms OIT.ThirdWayCompanion.life_base
#print axioms OIT.ThirdWayCompanion.life_no_first_cause
#print axioms OIT.ThirdWayCompanion.life_cause_irrefl
#print axioms OIT.ThirdWayCompanion.alternating_individual
#print axioms OIT.ThirdWayCompanion.alternating_no_empty
#print axioms OIT.ThirdWayCompanion.last_bounded
#print axioms OIT.ThirdWayCompanion.last_birth_iff
#print axioms OIT.ThirdWayCompanion.last_generation
#print axioms OIT.ThirdWayCompanion.last_occupied_iff
#print axioms OIT.ThirdWayCompanion.last_no_from_nothing
#print axioms OIT.ThirdWayCompanion.last_base
#print axioms OIT.ThirdWayCompanion.last_some_empty
#print axioms OIT.ThirdWayCompanion.temporal_emptiness_independent
#print axioms OIT.ThirdWayCompanion.strong_temporal_countermodel
#eval Lean.versionString

/- Nevremenski Third Way companion. R is existential dependence, not time.
   C and N are first-order unary predicates, not modal operators.
   Necessity is not defined by independence; the proposed target combines both.
   The well-foundedness tests are metatheoretic, not first-order axioms. -/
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

-- Independent existence follows if the whole dependence relation terminates.
theorem root_is_necessary (m : Model) (C N : m.D → Prop)
    (h : LocalBase m C N) (x : m.D) (hx : ¬ Derived m x) : N x := by
  classical
  by_contra hn
  exact hx (h.2.2.2.2 x ((h.2.2.2.1 x).mpr hn))

theorem coverage_suffices (m : Model) (C N : m.D → Prop)
    (h : LocalBase m C N) (hc : BridgeOmega m) : IndependentNecessary m N := by
  obtain ⟨x, _⟩ := h.2.2.1
  obtain ⟨z, _, hz, _⟩ := hc x (h.2.1 x)
  exact ⟨z, root_is_necessary m C N h z hz, hz⟩

theorem wellFounded_suffices (m : Model) (C N : m.D → Prop)
    (h : LocalBase m C N) (hw : WellFounded m.R) : IndependentNecessary m N := by
  obtain ⟨x, _⟩ := h.2.2.1
  obtain ⟨z, hz, _⟩ := IdentityGroundingAudit.terminal_ancestor m h.1.1 hw x
  exact ⟨z, root_is_necessary m C N h z hz, hz⟩

-- If only necessary-to-necessary descent is forbidden, closure is essential.
theorem necessary_wf_with_closure (m : Model) (N : m.D → Prop)
    (hne : NecessaryExists m N) (hw : NecessaryWF m N)
    (hc : NecessaryClosure m N) : IndependentNecessary m N := by
  classical
  obtain ⟨x, hx⟩ := hne
  have aux : ∀ x : m.D, N x → IndependentNecessary m N := by
    intro z
    refine hw.induction (C := fun v => N v → IndependentNecessary m N) z ?_
    intro v ih hv
    by_cases hd : Derived m v
    · obtain ⟨y, hy, hr⟩ := hc v hv hd
      exact ih y ⟨hy, hv, hr⟩ hy
    · exact ⟨v, hv, hd⟩
  exact aux x hx

-- Negative model: every being is derived, even if all finite collections
-- have a shared provider. Natural numbers are labels, not moments.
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

theorem shared_pair_ground : CommonPairGround regress := by
  intro x y
  change Nat at x y
  change ∃ z : Nat, x < z ∧ y < z
  exact ⟨x + y + 1, by omega, by omega⟩

theorem shared_bounded_ground (n : Nat) :
    ∃ z : regress.D, ∀ x : Nat, x ≤ n → regress.R z x := by
  refine ⟨n + 1, ?_⟩
  intro x hx
  change x < n + 1
  omega

theorem regress_no_global_source : ¬ GlobalSource regress := by
  rintro ⟨z, hz⟩
  have hne : Nat.succ z ≠ z := Nat.succ_ne_self z
  have hr := hz (Nat.succ z) hne
  change Nat.succ z < z at hr
  omega

theorem no_necessary_exists : ¬ NecessaryExists regress noNecessary := by
  rintro ⟨x, hx⟩
  exact hx

theorem regress_no_independent_necessary (N : regress.D → Prop) :
    ¬ IndependentNecessary regress N := by
  rintro ⟨x, _, hx⟩
  exact hx (regress_every_derived x)

theorem regress_has_regress : Extension.HasRegress regress := by
  refine ⟨fun n => n, ?_⟩
  intro n
  exact Nat.lt_succ_self n

theorem strong_vertical_countermodel :
    LocalBase regress allContingent noNecessary ∧ CommonPairGround regress ∧
    (∀ n : Nat, ∃ z : regress.D, ∀ x : Nat, x ≤ n → regress.R z x) ∧
    ¬ GlobalSource regress ∧ ¬ NecessaryExists regress noNecessary ∧
    ¬ IndependentNecessary regress noNecessary := by
  exact ⟨all_contingent_base, shared_pair_ground, shared_bounded_ground,
    regress_no_global_source, no_necessary_exists, regress_no_independent_necessary _⟩

-- Nonvacuous test of the second step: one necessary but derived being.
-- The necessity-only subrelation is empty, while the full relation is not.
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

theorem mixed_necessary_edge_empty (x y : regress.D)
    (h : mixedN x ∧ mixedN y ∧ regress.R x y) : False := by
  obtain ⟨hx, hy, hr⟩ := h
  change x = Nat.zero at hx
  change y = Nat.zero at hy
  change Nat.lt y x at hr
  exact (Nat.ne_of_lt hr) (hy.trans hx.symm)

theorem mixed_necessary_wf : NecessaryWF regress mixedN := by
  refine ⟨fun x => Acc.intro x ?_⟩
  intro y hy
  exact False.elim (mixed_necessary_edge_empty y x hy)

theorem mixed_no_closure : ¬ NecessaryClosure regress mixedN := by
  intro h
  obtain ⟨y, hy, hr⟩ := h Nat.zero rfl (regress_every_derived Nat.zero)
  exact mixed_necessary_edge_empty y Nat.zero ⟨hy, rfl, hr⟩

theorem second_stage_countermodel :
    LocalBase regress mixedC mixedN ∧ NecessaryExists regress mixedN ∧
      NecessaryWF regress mixedN ∧ ¬ IndependentNecessary regress mixedN ∧
      ¬ NecessaryClosure regress mixedN := by
  exact ⟨mixed_base, mixed_has_necessary, mixed_necessary_wf,
    regress_no_independent_necessary _, mixed_no_closure⟩

-- Positive model, same local axioms.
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

theorem vertical_independence :
    (∃ (m : Model) (C N : m.D → Prop), LocalBase m C N ∧ IndependentNecessary m N) ∧
    (∃ (m : Model) (C N : m.D → Prop), LocalBase m C N ∧ ¬ IndependentNecessary m N) := by
  exact ⟨⟨pair, pairC, pairN, positive_base, positive_target⟩,
    ⟨regress, allContingent, noNecessary, all_contingent_base, regress_no_independent_necessary _⟩⟩

end OIT.VerticalThirdWayCompanion

#print axioms OIT.VerticalThirdWayCompanion.root_is_necessary
#print axioms OIT.VerticalThirdWayCompanion.coverage_suffices
#print axioms OIT.VerticalThirdWayCompanion.wellFounded_suffices
#print axioms OIT.VerticalThirdWayCompanion.necessary_wf_with_closure
#print axioms OIT.VerticalThirdWayCompanion.regress_every_derived
#print axioms OIT.VerticalThirdWayCompanion.all_contingent_base
#print axioms OIT.VerticalThirdWayCompanion.shared_pair_ground
#print axioms OIT.VerticalThirdWayCompanion.shared_bounded_ground
#print axioms OIT.VerticalThirdWayCompanion.regress_no_global_source
#print axioms OIT.VerticalThirdWayCompanion.no_necessary_exists
#print axioms OIT.VerticalThirdWayCompanion.regress_no_independent_necessary
#print axioms OIT.VerticalThirdWayCompanion.regress_has_regress
#print axioms OIT.VerticalThirdWayCompanion.strong_vertical_countermodel
#print axioms OIT.VerticalThirdWayCompanion.mixed_base
#print axioms OIT.VerticalThirdWayCompanion.mixed_has_necessary
#print axioms OIT.VerticalThirdWayCompanion.mixed_necessary_edge_empty
#print axioms OIT.VerticalThirdWayCompanion.mixed_necessary_wf
#print axioms OIT.VerticalThirdWayCompanion.mixed_no_closure
#print axioms OIT.VerticalThirdWayCompanion.second_stage_countermodel
#print axioms OIT.VerticalThirdWayCompanion.positive_base
#print axioms OIT.VerticalThirdWayCompanion.positive_target
#print axioms OIT.VerticalThirdWayCompanion.vertical_independence
#eval Lean.versionString

/- Third Way: necessity-causation vs existential dependence.
   N is an uninterpreted unary predicate, not a modal operator.
   K is an explicitly interpreted binary relation. WF is metatheoretic.
   The finite root of K is granted, not denied. The target is a root of R. -/
namespace OIT.NecessityCauseCompanion
open VerticalThirdWayCompanion

def KRoot (m : Model) (N : m.D → Prop) (K : m.D → m.D → Prop) (x : m.D) : Prop :=
  N x ∧ ¬ ∃ y, K y x

def ExactK (m : Model) (N : m.D → Prop) (K : m.D → m.D → Prop) : Prop :=
  ∀ x y, K x y ↔ N x ∧ N y ∧ m.R x y

def KCovers (m : Model) (N : m.D → Prop) (K : m.D → m.D → Prop) : Prop :=
  ∃ z, KRoot m N K z ∧ ∀ x, N x → x ≠ z → K z x

def Transfer (m : Model) (N : m.D → Prop) (K : m.D → m.D → Prop) : Prop :=
  ∀ x, N x → Derived m x → ∃ y, K y x

def RichBase (m : Model) (C N : m.D → Prop) (K : m.D → m.D → Prop) : Prop :=
  LocalBase m C N ∧ ExactK m N K ∧ WellFounded K ∧ KCovers m N K ∧ (∃ x y, K x y)

theorem wf_gives_KRoot (m : Model) (N : m.D → Prop) (K : m.D → m.D → Prop)
    (he : ∃ x, N x) (hw : WellFounded K) (hs : ∀ x y, K x y → N x) :
    ∃ z, KRoot m N K z := by
  classical
  obtain ⟨x, hx⟩ := he
  have aux : ∀ v : m.D, N v → ∃ z, KRoot m N K z := by
    intro v
    refine hw.induction (C := fun w => N w → ∃ z, KRoot m N K z) v ?_
    intro w ih hn
    by_cases h : ∃ y, K y w
    · obtain ⟨y, hy⟩ := h
      exact ih y hy (hs y w hy)
    · exact ⟨w, hn, h⟩
  exact aux x hx

theorem independent_is_KRoot (m : Model) (N : m.D → Prop) (K : m.D → m.D → Prop)
    (h : ExactK m N K) (x : m.D) (hn : N x) (hr : ¬ Derived m x) : KRoot m N K x := by
  refine ⟨hn, ?_⟩
  rintro ⟨y, hy⟩
  exact hr ⟨y, ((h y x).mp hy).2.2⟩

theorem transfer_iff_closure (m : Model) (N : m.D → Prop) (K : m.D → m.D → Prop)
    (h : ExactK m N K) : Transfer m N K ↔ NecessaryClosure m N := by
  constructor
  · intro ht x hx hd
    obtain ⟨y, hy⟩ := ht x hx hd
    exact ⟨y, ((h y x).mp hy).1, ((h y x).mp hy).2.2⟩
  · intro hc x hx hd
    obtain ⟨y, hy, hr⟩ := hc x hx hd
    exact ⟨y, (h y x).mpr ⟨hy, hx, hr⟩⟩

theorem transfer_iff_root_independent (m : Model) (N : m.D → Prop) (K : m.D → m.D → Prop) :
    Transfer m N K ↔ ∀ x, KRoot m N K x → ¬ Derived m x := by
  classical
  constructor
  · intro ht x hx hd
    exact hx.2 (ht x hx.1 hd)
  · intro hr x hx hd
    by_contra hn
    exact (hr x ⟨hx, hn⟩) hd

theorem rich_with_transfer (m : Model) (C N : m.D → Prop) (K : m.D → m.D → Prop)
    (h : RichBase m C N K) (ht : Transfer m N K) : IndependentNecessary m N := by
  obtain ⟨z, hz, _⟩ := h.2.2.2.1
  exact ⟨z, hz.1, (transfer_iff_root_independent m N K).mp ht z hz⟩

-- Same N and K in both models. 1 causes the necessity of 0.
def twoN (x : Nat) : Prop := x = 0 ∨ x = 1
def twoC (x : Nat) : Prop := ¬ twoN x
def twoK (x y : Nat) : Prop := x = 1 ∧ y = 0

theorem twoK_wf : WellFounded twoK := by
  refine ⟨fun x => Acc.intro x ?_⟩
  intro y hy
  refine Acc.intro y ?_
  intro z hz
  have h1 : y = 1 := hy.1
  have h0 : y = 0 := hz.2
  omega

theorem twoK_nonempty : ∃ x y, twoK x y := ⟨1, 0, rfl, rfl⟩

theorem regress_two_local : LocalBase regress twoC twoN := by
  refine ⟨regress_basis, ?_, ?_, ?_, ?_⟩
  · intro x; trivial
  · exact ⟨(2 : Nat), by simp [twoC, twoN]⟩
  · intro x; rfl
  · intro x hx; exact regress_every_derived x

theorem regress_exactK : ExactK regress twoN twoK := by
  intro x y
  change Nat at x y
  change (x = 1 ∧ y = 0) ↔ (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) ∧ y < x
  omega

theorem regress_K_covers : KCovers regress twoN twoK := by
  refine ⟨(1 : Nat), ⟨Or.inr rfl, ?_⟩, ?_⟩
  · rintro ⟨y, hy⟩
    have hh : (1 : Nat) = 0 := hy.2
    omega
  · intro x hx hne
    change Nat at x
    change x = 0 ∨ x = 1 at hx
    change x ≠ (1 : Nat) at hne
    exact ⟨rfl, hx.resolve_right hne⟩

theorem negative_rich : RichBase regress twoC twoN twoK :=
  ⟨regress_two_local, regress_exactK, twoK_wf, regress_K_covers, twoK_nonempty⟩

theorem negative_not_transfer : ¬ Transfer regress twoN twoK := by
  intro h
  obtain ⟨z, hz, _⟩ := regress_K_covers
  exact hz.2 (h z hz.1 (regress_every_derived z))

theorem strong_necessity_cause_countermodel :
    RichBase regress twoC twoN twoK ∧ ¬ IndependentNecessary regress twoN ∧
    ¬ Transfer regress twoN twoK ∧ CommonPairGround regress :=
  ⟨negative_rich, regress_no_independent_necessary _, negative_not_transfer, shared_pair_ground⟩

-- Positive model: same domain, necessity predicates, and necessity-causation.
-- Only existential dependence changes.
def oneSource : Model where
  D := Nat
  R := fun x y => x = 1 ∧ y ≠ 1
  sphere := fun _ => True
  marker := fun x => x ≠ 1

theorem oneSource_basis : Basis oneSource := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx; exact hx.2 hx.1
  · intro x y z hxy hyz; exact False.elim (hxy.2 hyz.1)
  · intro x y h; exact ⟨True.intro, True.intro⟩
  · exact ⟨(1 : Nat), True.intro⟩
  · exact ⟨Nat.zero, by change (0 : Nat) ≠ 1; decide⟩
  · intro x hx; exact ⟨(1 : Nat), rfl, hx⟩

theorem oneSource_local : LocalBase oneSource twoC twoN := by
  refine ⟨oneSource_basis, ?_, ?_, ?_, ?_⟩
  · intro x; trivial
  · exact ⟨(2 : Nat), by simp [twoC, twoN]⟩
  · intro x; rfl
  · intro x hx
    exact ⟨(1 : Nat), rfl, fun he => hx (Or.inr he)⟩

theorem oneSource_exactK : ExactK oneSource twoN twoK := by
  intro x y
  change Nat at x y
  change (x = 1 ∧ y = 0) ↔ (x = 0 ∨ x = 1) ∧ (y = 0 ∨ y = 1) ∧ (x = 1 ∧ y ≠ 1)
  omega

theorem oneSource_K_covers : KCovers oneSource twoN twoK := by
  exact regress_K_covers

theorem positive_rich : RichBase oneSource twoC twoN twoK :=
  ⟨oneSource_local, oneSource_exactK, twoK_wf, oneSource_K_covers, twoK_nonempty⟩

theorem positive_independent : IndependentNecessary oneSource twoN := by
  refine ⟨(1 : Nat), Or.inr rfl, ?_⟩
  rintro ⟨y, hy⟩
  exact hy.2 rfl

theorem positive_transfer : Transfer oneSource twoN twoK := by
  intro x hx hd
  obtain ⟨y, hy⟩ := hd
  change Nat at x y
  change x = 0 ∨ x = 1 at hx
  change y = 1 ∧ x ≠ 1 at hy
  have h0 : x = 0 := hx.resolve_right hy.2
  exact ⟨(1 : Nat), rfl, h0⟩

theorem necessity_cause_independence :
    (∃ (m : Model) (C N : m.D → Prop) (K : m.D → m.D → Prop),
      RichBase m C N K ∧ IndependentNecessary m N) ∧
    (∃ (m : Model) (C N : m.D → Prop) (K : m.D → m.D → Prop),
      RichBase m C N K ∧ ¬ IndependentNecessary m N) :=
  ⟨⟨oneSource, twoC, twoN, twoK, positive_rich, positive_independent⟩,
   ⟨regress, twoC, twoN, twoK, negative_rich, regress_no_independent_necessary _⟩⟩

-- Separate test: the prohibition of necessity regress is not a consequence
-- of irreflexivity, transitivity and the local contingency premises.
def evenN (x : Nat) : Prop := x % 2 = 0
def oddC (x : Nat) : Prop := ¬ evenN x
def evenK (x y : Nat) : Prop := evenN x ∧ evenN y ∧ y < x

theorem even_local : LocalBase regress oddC evenN := by
  refine ⟨regress_basis, ?_, ?_, ?_, ?_⟩
  · intro x; trivial
  · exact ⟨(1 : Nat), by change ¬ ((1 : Nat) % 2 = 0); decide⟩
  · intro x; rfl
  · intro x hx; exact regress_every_derived x

theorem even_exactK : ExactK regress evenN evenK := by
  intro x y; rfl

theorem even_no_KRoot : ¬ ∃ x, KRoot regress evenN evenK x := by
  rintro ⟨x, hx, hn⟩
  change Nat at x
  change x % 2 = 0 at hx
  apply hn
  refine ⟨x + 2, ?_, hx, by omega⟩
  change (x + 2) % 2 = 0
  omega

theorem even_not_wf : ¬ WellFounded evenK := by
  intro hw
  apply even_no_KRoot
  exact wf_gives_KRoot regress evenN evenK ⟨Nat.zero, rfl⟩ hw (fun x y h => h.1)

theorem necessity_regress_countermodel :
    LocalBase regress oddC evenN ∧ ExactK regress evenN evenK ∧
    (∃ x : Nat, evenN x) ∧ ¬ WellFounded evenK ∧ ¬ (∃ x, KRoot regress evenN evenK x) :=
  ⟨even_local, even_exactK, ⟨0, rfl⟩, even_not_wf, even_no_KRoot⟩

end OIT.NecessityCauseCompanion

#print axioms OIT.NecessityCauseCompanion.wf_gives_KRoot
#print axioms OIT.NecessityCauseCompanion.independent_is_KRoot
#print axioms OIT.NecessityCauseCompanion.transfer_iff_closure
#print axioms OIT.NecessityCauseCompanion.transfer_iff_root_independent
#print axioms OIT.NecessityCauseCompanion.rich_with_transfer
#print axioms OIT.NecessityCauseCompanion.twoK_wf
#print axioms OIT.NecessityCauseCompanion.twoK_nonempty
#print axioms OIT.NecessityCauseCompanion.regress_two_local
#print axioms OIT.NecessityCauseCompanion.regress_exactK
#print axioms OIT.NecessityCauseCompanion.regress_K_covers
#print axioms OIT.NecessityCauseCompanion.negative_rich
#print axioms OIT.NecessityCauseCompanion.negative_not_transfer
#print axioms OIT.NecessityCauseCompanion.strong_necessity_cause_countermodel
#print axioms OIT.NecessityCauseCompanion.oneSource_basis
#print axioms OIT.NecessityCauseCompanion.oneSource_local
#print axioms OIT.NecessityCauseCompanion.oneSource_exactK
#print axioms OIT.NecessityCauseCompanion.oneSource_K_covers
#print axioms OIT.NecessityCauseCompanion.positive_rich
#print axioms OIT.NecessityCauseCompanion.positive_independent
#print axioms OIT.NecessityCauseCompanion.positive_transfer
#print axioms OIT.NecessityCauseCompanion.necessity_cause_independence
#print axioms OIT.NecessityCauseCompanion.even_local
#print axioms OIT.NecessityCauseCompanion.even_exactK
#print axioms OIT.NecessityCauseCompanion.even_no_KRoot
#print axioms OIT.NecessityCauseCompanion.even_not_wf
#print axioms OIT.NecessityCauseCompanion.necessity_regress_countermodel
#eval Lean.versionString

/- Essence and participation audit, motivated by ST I q44 a1 and DEE IV.
   E is an object-level unary proxy for essential possession of esse.
   e is a function proxy for essence/esse identity, not a complete theory of esse.
   P is reception of being; R existential dependence; K caused necessity.
   The full essential-source principle, combined with essential necessity,
   is granted as sufficient, not misrepresented as an invalid inference. -/
namespace OIT.EssenceParticipationCompanion
open VerticalThirdWayCompanion NecessityCauseCompanion

def ExactIdentity (m : Model) (E : m.D → Prop) (e : m.D → m.D) : Prop :=
  ∀ x, E x ↔ e x = x

def ReceivedExactly (m : Model) (E : m.D → Prop) (P : m.D → m.D → Prop) : Prop :=
  ∀ x, ¬ E x ↔ ∃ y, P y x

def ReceptionSound (m : Model) (P : m.D → m.D → Prop) : Prop :=
  ∀ x y, P x y → m.R x y

def EssentialOrigin (m : Model) (E : m.D → Prop) (P : m.D → m.D → Prop) : Prop :=
  ∀ x, ¬ E x → ∃ y, E y ∧ P y x

def EssentialNecessary (m : Model) (E N : m.D → Prop) : Prop :=
  ∀ x, E x → N x

def EssentialIndependent (m : Model) (E : m.D → Prop) : Prop :=
  ∀ x, E x → ¬ Derived m x

def WeakBase (m : Model) (C N E : m.D → Prop) (K P : m.D → m.D → Prop)
    (e : m.D → m.D) : Prop :=
  RichBase m C N K ∧ ExactIdentity m E e ∧ ReceivedExactly m E P ∧
    ReceptionSound m P ∧ (∃ x, E x ∧ N x) ∧ (∃ x, ¬ E x)

-- A genuine positive result: both substantive bridges suffice.
theorem essential_origin_transfer (m : Model) (N E : m.D → Prop)
    (K P : m.D → m.D → Prop) (ht : ∀ u v w, m.R u v → m.R v w → m.R u w)
    (hk : ExactK m N K) (hs : ReceptionSound m P)
    (ho : EssentialOrigin m E P) (hn : EssentialNecessary m E N) : Transfer m N K := by
  classical
  intro x hx hd
  obtain ⟨y, hy⟩ := hd
  by_cases he : E y
  · exact ⟨y, (hk y x).mpr ⟨hn y he, hx, hy⟩⟩
  · obtain ⟨z, hz, hp⟩ := ho y he
    exact ⟨z, (hk z x).mpr ⟨hn z hz, hx, ht z y x (hs z y hp) hy⟩⟩

theorem full_bridges_suffice (m : Model) (C N E : m.D → Prop)
    (K P : m.D → m.D → Prop) (e : m.D → m.D) (h : WeakBase m C N E K P e)
    (ho : EssentialOrigin m E P) (hn : EssentialNecessary m E N) : IndependentNecessary m N := by
  obtain ⟨hr, _, _, hs, _, _⟩ := h
  exact rich_with_transfer m C N K hr
    (essential_origin_transfer m N E K P hr.1.1.1.2.1 hr.2.1 hs ho hn)

-- Distinct stronger premise: essential identity implies existential independence.
-- If granted, a known necessary E witness already yields the target.
theorem essential_independence_suffices (m : Model) (N E : m.D → Prop)
    (he : ∃ x, E x ∧ N x) (hi : EssentialIndependent m E) : IndependentNecessary m N := by
  obtain ⟨x, hx, hn⟩ := he
  exact ⟨x, hn, hi x hx⟩

-- Negative model A: every non-essential being receives from some other being.
-- All essential beings are necessary, but essential-source coverage is absent.
def singleE (x : Nat) : Prop := x = 1
def singleEssence (_ : Nat) : Nat := 1
def weakP (m : Model) (E : m.D → Prop) (x y : m.D) : Prop := m.R x y ∧ ¬ E y

theorem regress_single_identity : ExactIdentity regress singleE singleEssence := by
  intro x
  change x = (1 : Nat) ↔ (1 : Nat) = x
  exact ⟨Eq.symm, Eq.symm⟩

theorem weak_sound (m : Model) (E : m.D → Prop) : ReceptionSound m (weakP m E) := by
  intro x y h; exact h.1

theorem regress_weak_received : ReceivedExactly regress singleE (weakP regress singleE) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := regress_every_derived x
    exact ⟨y, hy, hx⟩
  · rintro ⟨y, hy⟩; exact hy.2

theorem regress_single_necessary : EssentialNecessary regress singleE twoN := by
  intro x hx; exact Or.inr hx

theorem regress_weak_base : WeakBase regress twoC twoN singleE twoK (weakP regress singleE) singleEssence := by
  refine ⟨negative_rich, regress_single_identity, regress_weak_received, weak_sound _ _, ?_, ?_⟩
  · exact ⟨(1 : Nat), rfl, Or.inr rfl⟩
  · exact ⟨(0 : Nat), by change (0 : Nat) ≠ 1; decide⟩

theorem regress_not_origin : ¬ EssentialOrigin regress singleE (weakP regress singleE) := by
  intro h
  obtain ⟨y, hy, hp⟩ := h (2 : Nat) (by change (2 : Nat) ≠ 1; decide)
  change Nat at y
  change y = (1 : Nat) at hy
  have hh : (2 : Nat) < y := hp.1
  omega

theorem regress_not_essential_independent : ¬ EssentialIndependent regress singleE := by
  intro h
  exact h (1 : Nat) rfl (regress_every_derived (1 : Nat))

theorem origin_gap :
    WeakBase regress twoC twoN singleE twoK (weakP regress singleE) singleEssence ∧
    EssentialNecessary regress singleE twoN ∧
    ¬ EssentialOrigin regress singleE (weakP regress singleE) ∧
    ¬ EssentialIndependent regress singleE ∧ ¬ Transfer regress twoN twoK ∧
    ¬ IndependentNecessary regress twoN :=
  ⟨regress_weak_base, regress_single_necessary, regress_not_origin,
    regress_not_essential_independent, negative_not_transfer, regress_no_independent_necessary _⟩

-- Negative model B: essential-source coverage is granted in full,
-- but the bridge from essential possession to necessity is not assumed.
def oddE (x : Nat) : Prop := x % 2 = 1
def oddEssence (x : Nat) : Nat := if x % 2 = 1 then x else x + 1
def strongP (m : Model) (E : m.D → Prop) (x y : m.D) : Prop :=
  E x ∧ m.R x y ∧ ¬ E y

theorem odd_identity : ExactIdentity regress oddE oddEssence := by
  have hNat : ∀ n : Nat, oddE n ↔ oddEssence n = n := by
    intro n
    unfold oddE oddEssence
    by_cases h : n % 2 = 1
    · simp [h]
    · rw [if_neg h]
      constructor
      · exact fun hh => False.elim (h hh)
      · intro hh; omega
  exact hNat

theorem strong_sound (m : Model) (E : m.D → Prop) : ReceptionSound m (strongP m E) := by
  intro x y h; exact h.2.1

theorem regress_odd_origin : EssentialOrigin regress oddE (strongP regress oddE) := by
  intro x hx
  change Nat at x
  change ¬ x % 2 = 1 at hx
  have hy : oddE (x + 1) := by
    change (x + 1) % 2 = 1
    omega
  exact ⟨x + 1, hy, hy, (by change x < x + 1; omega), hx⟩

theorem regress_odd_received : ReceivedExactly regress oddE (strongP regress oddE) := by
  intro x
  constructor
  · intro h
    obtain ⟨y, _, hp⟩ := regress_odd_origin x h
    exact ⟨y, hp⟩
  · rintro ⟨y, hy⟩; exact hy.2.2

theorem regress_odd_base : WeakBase regress twoC twoN oddE twoK (strongP regress oddE) oddEssence := by
  refine ⟨negative_rich, odd_identity, regress_odd_received, strong_sound _ _, ?_, ?_⟩
  · exact ⟨(1 : Nat), by change (1 : Nat) % 2 = 1; decide, Or.inr rfl⟩
  · exact ⟨(0 : Nat), by change ¬ ((0 : Nat) % 2 = 1); decide⟩

theorem regress_odd_not_necessary : ¬ EssentialNecessary regress oddE twoN := by
  intro h
  have hh : twoN 3 := h (3 : Nat) (by change (3 : Nat) % 2 = 1; decide)
  change (3 : Nat) = 0 ∨ (3 : Nat) = 1 at hh
  omega

theorem necessity_gap :
    WeakBase regress twoC twoN oddE twoK (strongP regress oddE) oddEssence ∧
    EssentialOrigin regress oddE (strongP regress oddE) ∧
    ¬ EssentialNecessary regress oddE twoN ∧ ¬ Transfer regress twoN twoK ∧
    ¬ IndependentNecessary regress twoN :=
  ⟨regress_odd_base, regress_odd_origin, regress_odd_not_necessary,
    negative_not_transfer, regress_no_independent_necessary _⟩

-- Positive control: exactly the same N, K, E, essence function as model A.
theorem positive_identity : ExactIdentity oneSource singleE singleEssence := by
  intro x
  change x = (1 : Nat) ↔ (1 : Nat) = x
  exact ⟨Eq.symm, Eq.symm⟩

theorem positive_origin : EssentialOrigin oneSource singleE (weakP oneSource singleE) := by
  intro x hx
  exact ⟨(1 : Nat), rfl, ⟨rfl, hx⟩, hx⟩

theorem positive_received : ReceivedExactly oneSource singleE (weakP oneSource singleE) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y, _, hp⟩ := positive_origin x hx
    exact ⟨y, hp⟩
  · rintro ⟨y, hy⟩; exact hy.2

theorem positive_base : WeakBase oneSource twoC twoN singleE twoK (weakP oneSource singleE) singleEssence := by
  refine ⟨positive_rich, positive_identity, positive_received, weak_sound _ _, ?_, ?_⟩
  · exact ⟨(1 : Nat), rfl, Or.inr rfl⟩
  · exact ⟨(0 : Nat), by change (0 : Nat) ≠ 1; decide⟩

theorem positive_necessary : EssentialNecessary oneSource singleE twoN := by
  intro x hx; exact Or.inr hx

theorem positive_essential_independent : EssentialIndependent oneSource singleE := by
  intro x hx
  rintro ⟨y, hy⟩
  exact hy.2 hx

theorem independence_with_essential_necessity :
    (∃ (m : Model) (C N E : m.D → Prop) (K P : m.D → m.D → Prop) (e : m.D → m.D),
      WeakBase m C N E K P e ∧ EssentialNecessary m E N ∧ IndependentNecessary m N) ∧
    (∃ (m : Model) (C N E : m.D → Prop) (K P : m.D → m.D → Prop) (e : m.D → m.D),
      WeakBase m C N E K P e ∧ EssentialNecessary m E N ∧ ¬ IndependentNecessary m N) :=
  ⟨⟨oneSource, twoC, twoN, singleE, twoK, weakP oneSource singleE, singleEssence,
      positive_base, positive_necessary, positive_independent⟩,
   ⟨regress, twoC, twoN, singleE, twoK, weakP regress singleE, singleEssence,
      regress_weak_base, regress_single_necessary, regress_no_independent_necessary _⟩⟩

theorem independence_with_essential_origin :
    (∃ (m : Model) (C N E : m.D → Prop) (K P : m.D → m.D → Prop) (e : m.D → m.D),
      WeakBase m C N E K P e ∧ EssentialOrigin m E P ∧ IndependentNecessary m N) ∧
    (∃ (m : Model) (C N E : m.D → Prop) (K P : m.D → m.D → Prop) (e : m.D → m.D),
      WeakBase m C N E K P e ∧ EssentialOrigin m E P ∧ ¬ IndependentNecessary m N) :=
  ⟨⟨oneSource, twoC, twoN, singleE, twoK, weakP oneSource singleE, singleEssence,
      positive_base, positive_origin, positive_independent⟩,
   ⟨regress, twoC, twoN, oddE, twoK, strongP regress oddE, oddEssence,
      regress_odd_base, regress_odd_origin, regress_no_independent_necessary _⟩⟩

end OIT.EssenceParticipationCompanion

#print axioms OIT.EssenceParticipationCompanion.essential_origin_transfer
#print axioms OIT.EssenceParticipationCompanion.full_bridges_suffice
#print axioms OIT.EssenceParticipationCompanion.essential_independence_suffices
#print axioms OIT.EssenceParticipationCompanion.regress_single_identity
#print axioms OIT.EssenceParticipationCompanion.weak_sound
#print axioms OIT.EssenceParticipationCompanion.regress_weak_received
#print axioms OIT.EssenceParticipationCompanion.regress_single_necessary
#print axioms OIT.EssenceParticipationCompanion.regress_weak_base
#print axioms OIT.EssenceParticipationCompanion.regress_not_origin
#print axioms OIT.EssenceParticipationCompanion.regress_not_essential_independent
#print axioms OIT.EssenceParticipationCompanion.origin_gap
#print axioms OIT.EssenceParticipationCompanion.odd_identity
#print axioms OIT.EssenceParticipationCompanion.strong_sound
#print axioms OIT.EssenceParticipationCompanion.regress_odd_origin
#print axioms OIT.EssenceParticipationCompanion.regress_odd_received
#print axioms OIT.EssenceParticipationCompanion.regress_odd_base
#print axioms OIT.EssenceParticipationCompanion.regress_odd_not_necessary
#print axioms OIT.EssenceParticipationCompanion.necessity_gap
#print axioms OIT.EssenceParticipationCompanion.positive_identity
#print axioms OIT.EssenceParticipationCompanion.positive_origin
#print axioms OIT.EssenceParticipationCompanion.positive_received
#print axioms OIT.EssenceParticipationCompanion.positive_base
#print axioms OIT.EssenceParticipationCompanion.positive_necessary
#print axioms OIT.EssenceParticipationCompanion.positive_essential_independent
#print axioms OIT.EssenceParticipationCompanion.independence_with_essential_necessity
#print axioms OIT.EssenceParticipationCompanion.independence_with_essential_origin
#eval Lean.versionString

/- Cohoe/Oberle companion: a semantic reconstruction, not a literal
   translation of every metaphysical commitment of either author.
   Cohoe (2013), DOI 10.1080/09608788.2013.816934.
   P = exercised causal power of a specified kind, I = intrinsic possession
   of that power. R = ontological priority, not temporal priority.
   The least-solution comparison is in the metatheory, not object-level SOL. -/
namespace OIT.CohoeCompanion

def WeakRule (m : Model) (P I : m.D → Prop) : Prop :=
  ∀ x, P x ↔ I x ∨ ∃ y, m.R y x ∧ P y

def StrongRule (m : Model) (P I : m.D → Prop) : Prop :=
  ∀ x, P x ↔ I x ∨ (Derived m x ∧ ∀ y, m.R y x → P y)

def IntrinsicExact (m : Model) (P I : m.D → Prop) : Prop :=
  ∀ x, I x ↔ P x ∧ ¬ Derived m x

def Upstream (m : Model) (P : m.D → Prop) : Prop :=
  ∀ x y, P x → m.R y x → P y

def Effective (m : Model) (P : m.D → Prop) : Prop :=
  ∃ x y, m.R x y ∧ P x ∧ P y

def Origin (m : Model) (P I : m.D → Prop) : Prop :=
  ∀ x, P x → ∃ y, I y ∧ (y = x ∨ m.R y x)

def Reach (m : Model) (I : m.D → Prop) (x : m.D) : Prop :=
  ∃ y, I y ∧ (y = x ∨ m.R y x)

def LeastWeak (m : Model) (P I : m.D → Prop) : Prop :=
  ∀ Q : m.D → Prop, WeakRule m Q I → ∀ x, P x → Q x

def LeastStrong (m : Model) (P I : m.D → Prop) : Prop :=
  ∀ Q : m.D → Prop, StrongRule m Q I → ∀ x, P x → Q x

def LocalBase (m : Model) (P I : m.D → Prop) : Prop :=
  Basis m ∧ (∀ x, m.sphere x) ∧ StrongRule m P I ∧
    IntrinsicExact m P I ∧ Upstream m P ∧ Effective m P

theorem strong_forward (m : Model) (P I : m.D → Prop)
    (h : StrongRule m P I) (x : m.D) (hx : P x) :
    I x ∨ ∃ y, m.R y x ∧ P y := by
  rcases (h x).mp hx with hi | ⟨⟨y, hy⟩, ha⟩
  · exact Or.inl hi
  · exact Or.inr ⟨y, hy, ha y hy⟩

-- Removing any required predecessor's power blocks a nonintrinsic member.
theorem missing_predecessor_blocks (m : Model) (P I : m.D → Prop)
    (h : StrongRule m P I) (x y : m.D) (hi : ¬ I x)
    (hy : m.R y x) (hn : ¬ P y) : ¬ P x := by
  intro hp
  rcases (h x).mp hp with hh | ⟨_, ha⟩
  · exact hi hh
  · exact hn (ha y hy)

theorem origin_suffices (m : Model) (P I : m.D → Prop)
    (h : Effective m P) (ho : Origin m P I) : ∃ x, I x := by
  obtain ⟨x, y, _, hx, _⟩ := h
  obtain ⟨z, hz, _⟩ := ho x hx
  exact ⟨z, hz⟩

theorem origin_gives_root (m : Model) (P I : m.D → Prop)
    (h : LocalBase m P I) (ho : Origin m P I) : Omega m := by
  obtain ⟨_, hs, _, hi, _, he⟩ := h
  obtain ⟨x, hx⟩ := origin_suffices m P I he ho
  exact ⟨x, hs x, ((hi x).mp hx).2⟩

theorem reach_weak (m : Model) (I : m.D → Prop)
    (ht : ∀ u v w, m.R u v → m.R v w → m.R u w) :
    WeakRule m (Reach m I) I := by
  intro x
  constructor
  · rintro ⟨y, hy, h⟩
    rcases h with he | hr
    · exact Or.inl (he ▸ hy)
    · exact Or.inr ⟨y, hr, y, hy, Or.inl rfl⟩
  · intro h
    rcases h with hi | ⟨y, hy, z, hz, hzy⟩
    · exact ⟨x, hi, Or.inl rfl⟩
    · refine ⟨z, hz, Or.inr ?_⟩
      rcases hzy with he | hr
      · exact he.symm ▸ hy
      · exact ht z y x hr hy

theorem reach_subset (m : Model) (I Q : m.D → Prop)
    (h : WeakRule m Q I) : ∀ x, Reach m I x → Q x := by
  rintro x ⟨y, hy, hxy⟩
  have hq : Q y := (h y).mpr (Or.inl hy)
  rcases hxy with he | hr
  · exact he ▸ hq
  · exact (h x).mpr (Or.inr ⟨y, hr, hq⟩)

theorem least_weak_iff_origin (m : Model) (P I : m.D → Prop)
    (ht : ∀ u v w, m.R u v → m.R v w → m.R u w) :
    LeastWeak m P I ↔ Origin m P I := by
  constructor
  · intro h x hx
    exact h (Reach m I) (reach_weak m I ht) x hx
  · intro h Q hq x hx
    exact reach_subset m I Q hq x (h x hx)

theorem least_weak_with_effect_gives_root (m : Model) (P I : m.D → Prop)
    (h : LocalBase m P I) (hl : LeastWeak m P I) : Omega m :=
  origin_gives_root m P I h ((least_weak_iff_origin m P I h.1.1.2.1).mp hl)

-- Well-foundedness is sufficient, but is not a consequence of the local laws.
theorem wellFounded_origin (m : Model) (P I : m.D → Prop)
    (hw : WellFounded m.R)
    (ht : ∀ u v w, m.R u v → m.R v w → m.R u w)
    (hs : StrongRule m P I) : Origin m P I := by
  intro x
  refine hw.induction (C := fun a => P a → ∃ z, I z ∧ (z = a ∨ m.R z a)) x ?_
  intro a ih ha
  rcases strong_forward m P I hs a ha with hi | ⟨b, hb, hp⟩
  · exact ⟨a, hi, Or.inl rfl⟩
  · obtain ⟨z, hz, hzb⟩ := ih b hb hp
    refine ⟨z, hz, Or.inr ?_⟩
    rcases hzb with he | hr
    · exact he.symm ▸ hb
    · exact ht z b a hr hb

theorem wellFounded_effect_gives_root (m : Model) (P I : m.D → Prop)
    (h : LocalBase m P I) (hw : WellFounded m.R) : Omega m :=
  origin_gives_root m P I h (wellFounded_origin m P I hw h.1.1.2.1 h.2.2.1)

def allPower (m : Model) (_ : m.D) : Prop := True
def noPower (m : Model) (_ : m.D) : Prop := False

theorem empty_strong (m : Model) : StrongRule m (noPower m) (noPower m) := by
  intro x
  constructor
  · intro h; exact False.elim h
  · intro h
    rcases h with hi | ⟨⟨y, hy⟩, ha⟩
    · exact hi
    · exact ha y hy

theorem empty_weak (m : Model) : WeakRule m (noPower m) (noPower m) := by
  intro x
  constructor
  · intro h; exact False.elim h
  · intro h
    rcases h with hi | ⟨y, _, hp⟩
    · exact hi
    · exact hp

theorem least_strong_no_intrinsic (m : Model) (P : m.D → Prop)
    (h : LeastStrong m P (noPower m)) : ∀ x, ¬ P x := by
  intro x hx
  exact h (noPower m) (empty_strong m) x hx

theorem least_weak_no_intrinsic (m : Model) (P : m.D → Prop)
    (h : LeastWeak m P (noPower m)) : ∀ x, ¬ P x := by
  intro x hx
  exact h (noPower m) (empty_weak m) x hx

theorem regress_power_strong : StrongRule regress (allPower regress) (noPower regress) := by
  intro x
  constructor
  · intro _
    exact Or.inr ⟨VerticalThirdWayCompanion.regress_every_derived x, fun _ _ => True.intro⟩
  · intro _; exact True.intro

theorem regress_power_weak : WeakRule regress (allPower regress) (noPower regress) := by
  intro x
  constructor
  · intro _
    obtain ⟨y, hy⟩ := VerticalThirdWayCompanion.regress_every_derived x
    exact Or.inr ⟨y, hy, True.intro⟩
  · intro _; exact True.intro

theorem regress_exact : IntrinsicExact regress (allPower regress) (noPower regress) := by
  intro x
  constructor
  · intro h; exact False.elim h
  · intro h; exact h.2 (VerticalThirdWayCompanion.regress_every_derived x)

theorem all_upstream (m : Model) : Upstream m (allPower m) := by
  intro x y hx hr; exact True.intro

theorem regress_effective : Effective regress (allPower regress) := by
  exact ⟨(1 : Nat), (0 : Nat), (by change (0 : Nat) < 1; decide), True.intro, True.intro⟩

theorem regress_local : LocalBase regress (allPower regress) (noPower regress) :=
  ⟨regress_basis, fun _ => True.intro, regress_power_strong, regress_exact,
    all_upstream regress, regress_effective⟩

theorem regress_no_origin : ¬ Origin regress (allPower regress) (noPower regress) := by
  intro h
  obtain ⟨y, hy, _⟩ := h Nat.zero True.intro
  exact hy

theorem regress_not_least_weak : ¬ LeastWeak regress (allPower regress) (noPower regress) := by
  intro h
  exact least_weak_no_intrinsic regress (allPower regress) h Nat.zero True.intro

theorem regress_not_least_strong : ¬ LeastStrong regress (allPower regress) (noPower regress) := by
  intro h
  exact least_strong_no_intrinsic regress (allPower regress) h Nat.zero True.intro

theorem same_structure_two_solutions :
    StrongRule regress (allPower regress) (noPower regress) ∧
    StrongRule regress (noPower regress) (noPower regress) ∧
    WeakRule regress (allPower regress) (noPower regress) ∧
    WeakRule regress (noPower regress) (noPower regress) ∧
    (∃ x, allPower regress x ∧ ¬ noPower regress x) :=
  ⟨regress_power_strong, empty_strong regress, regress_power_weak,
    empty_weak regress, ⟨Nat.zero, True.intro, fun h => h⟩⟩

theorem strong_countermodel :
    LocalBase regress (allPower regress) (noPower regress) ∧
    WeakRule regress (allPower regress) (noPower regress) ∧
    ¬ (∃ x, noPower regress x) ∧ ¬ Omega regress ∧
    ¬ Origin regress (allPower regress) (noPower regress) ∧
    ¬ LeastWeak regress (allPower regress) (noPower regress) ∧
    ¬ LeastStrong regress (allPower regress) (noPower regress) :=
  ⟨regress_local, regress_power_weak, (by rintro ⟨x, hx⟩; exact hx),
    regress_no_omega, regress_no_origin, regress_not_least_weak, regress_not_least_strong⟩

-- Positive control, same laws and actual efficacy, with an intrinsic source.
def pairIntrinsic (x : Bool) : Prop := x = false

theorem pair_exact : IntrinsicExact pair (allPower pair) pairIntrinsic := by
  intro x
  cases x <;> simp [pairIntrinsic, allPower, Derived, pair]

theorem pair_power_strong : StrongRule pair (allPower pair) pairIntrinsic := by
  intro x
  constructor
  · intro _
    cases x
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨false, rfl, rfl⟩, fun _ _ => True.intro⟩
  · intro _; exact True.intro

theorem pair_power_weak : WeakRule pair (allPower pair) pairIntrinsic := by
  intro x
  constructor
  · intro _
    cases x
    · exact Or.inl rfl
    · exact Or.inr ⟨false, ⟨rfl, rfl⟩, True.intro⟩
  · intro _; exact True.intro

theorem pair_effective : Effective pair (allPower pair) :=
  ⟨false, true, ⟨rfl, rfl⟩, True.intro, True.intro⟩

theorem pair_local : LocalBase pair (allPower pair) pairIntrinsic :=
  ⟨pair_basis, fun _ => True.intro, pair_power_strong, pair_exact,
    all_upstream pair, pair_effective⟩

theorem pair_origin : Origin pair (allPower pair) pairIntrinsic := by
  intro x hx
  cases x
  · exact ⟨false, rfl, Or.inl rfl⟩
  · exact ⟨false, rfl, Or.inr ⟨rfl, rfl⟩⟩

theorem pair_least_strong : LeastStrong pair (allPower pair) pairIntrinsic := by
  intro Q h x hx
  have h0 : Q false := (h false).mpr (Or.inl rfl)
  cases x
  · exact h0
  · apply (h true).mpr
    refine Or.inr ⟨⟨false, rfl, rfl⟩, ?_⟩
    intro y hy
    have he : y = false := hy.1
    exact he.symm ▸ h0

theorem local_independence :
    (∃ (m : Model) (P I : m.D → Prop), LocalBase m P I ∧ WeakRule m P I ∧ Omega m) ∧
    (∃ (m : Model) (P I : m.D → Prop), LocalBase m P I ∧ WeakRule m P I ∧ ¬ Omega m) :=
  ⟨⟨pair, allPower pair, pairIntrinsic, pair_local, pair_power_weak, pair_omega⟩,
   ⟨regress, allPower regress, noPower regress, regress_local, regress_power_weak, regress_no_omega⟩⟩

end OIT.CohoeCompanion

#print axioms OIT.CohoeCompanion.strong_forward
#print axioms OIT.CohoeCompanion.missing_predecessor_blocks
#print axioms OIT.CohoeCompanion.origin_suffices
#print axioms OIT.CohoeCompanion.origin_gives_root
#print axioms OIT.CohoeCompanion.reach_weak
#print axioms OIT.CohoeCompanion.reach_subset
#print axioms OIT.CohoeCompanion.least_weak_iff_origin
#print axioms OIT.CohoeCompanion.least_weak_with_effect_gives_root
#print axioms OIT.CohoeCompanion.wellFounded_origin
#print axioms OIT.CohoeCompanion.wellFounded_effect_gives_root
#print axioms OIT.CohoeCompanion.empty_strong
#print axioms OIT.CohoeCompanion.empty_weak
#print axioms OIT.CohoeCompanion.least_strong_no_intrinsic
#print axioms OIT.CohoeCompanion.least_weak_no_intrinsic
#print axioms OIT.CohoeCompanion.regress_power_strong
#print axioms OIT.CohoeCompanion.regress_power_weak
#print axioms OIT.CohoeCompanion.regress_exact
#print axioms OIT.CohoeCompanion.all_upstream
#print axioms OIT.CohoeCompanion.regress_effective
#print axioms OIT.CohoeCompanion.regress_local
#print axioms OIT.CohoeCompanion.regress_no_origin
#print axioms OIT.CohoeCompanion.regress_not_least_weak
#print axioms OIT.CohoeCompanion.regress_not_least_strong
#print axioms OIT.CohoeCompanion.same_structure_two_solutions
#print axioms OIT.CohoeCompanion.strong_countermodel
#print axioms OIT.CohoeCompanion.pair_exact
#print axioms OIT.CohoeCompanion.pair_power_strong
#print axioms OIT.CohoeCompanion.pair_power_weak
#print axioms OIT.CohoeCompanion.pair_effective
#print axioms OIT.CohoeCompanion.pair_local
#print axioms OIT.CohoeCompanion.pair_origin
#print axioms OIT.CohoeCompanion.pair_least_strong
#print axioms OIT.CohoeCompanion.local_independence
#eval Lean.versionString
