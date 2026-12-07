import Mathlib

/-!
OIT — Maximal Admissible Basis and Warrant Stability Audit.
Semantic metatheory. The pool and the warrant functions are supplied,
not independently certified by the theorem. General maximal-extension
existence is a separate hypothesis here; the finite countermodels are
explicit. No unconditional impossibility of neutral reconstruction.
-/
namespace OIT.MaximalAdmissibleBasis

abbrev Claim (W : Type) := W → Prop
abbrev Premises (I W : Type) := I → W → Prop
def Sub {I : Type} (a b : I → Prop) : Prop := ∀ i, a i → b i
def Basis {I W : Type} (p : Premises I W) (a : I → Prop) : Claim W :=
  fun w => ∀ i, a i → p i w
def Entails {W : Type} (g q : Claim W) : Prop := ∀ w, g w → q w
def Sat {W : Type} (g : Claim W) : Prop := ∃ w, g w
def Open {W : Type} (g q : Claim W) : Prop :=
  (∃ w, g w ∧ q w) ∧ (∃ w, g w ∧ ¬ q w)
def Admissible {I W : Type} (p : Premises I W)
    (f pool a : I → Prop) : Prop :=
  Sub f a ∧ Sub a pool ∧ Sat (Basis p a)
def Maximal {I W : Type} (p : Premises I W)
    (f pool a : I → Prop) : Prop :=
  Admissible p f pool a ∧
    ∀ b, Admissible p f pool b → Sub a b → Sub b a
def Greatest {I W : Type} (p : Premises I W)
    (f pool a : I → Prop) : Prop :=
  Admissible p f pool a ∧ ∀ b, Admissible p f pool b → Sub b a
def Cofinal {I W : Type} (p : Premises I W)
    (f pool : I → Prop) : Prop :=
  ∀ a, Admissible p f pool a → ∃ m, Maximal p f pool m ∧ Sub a m

theorem sub_refl {I : Type} (a : I → Prop) : Sub a a := fun _ h => h

theorem models_reverse {I W : Type} (p : Premises I W)
    (a b : I → Prop) (h : Sub a b) :
    Entails (Basis p b) (Basis p a) :=
  fun _ hw i hi => hw i (h i hi)

theorem consequence_monotone {I W : Type} (p : Premises I W)
    (a b : I → Prop) (q : Claim W) (h : Sub a b)
    (ha : Entails (Basis p a) q) : Entails (Basis p b) q :=
  fun w hw => ha w (models_reverse p a b h w hw)

theorem openness_downward {I W : Type} (p : Premises I W)
    (a b : I → Prop) (q : Claim W) (h : Sub a b)
    (hb : Open (Basis p b) q) : Open (Basis p a) q := by
  obtain ⟨⟨x, hx, hp⟩, ⟨y, hy, hn⟩⟩ := hb
  exact ⟨⟨x, models_reverse p a b h x hx, hp⟩,
    ⟨y, models_reverse p a b h y hy, hn⟩⟩

theorem no_max_license_exact {I W : Type} (p : Premises I W)
    (f pool : I → Prop) (q : Claim W) (hc : Cofinal p f pool) :
    (∀ m, Maximal p f pool m → ¬ Entails (Basis p m) q) ↔
      (∀ a, Admissible p f pool a → ¬ Entails (Basis p a) q) := by
  constructor
  · intro hm a ha hq
    obtain ⟨m, hmax, hsub⟩ := hc a ha
    exact hm m hmax (consequence_monotone p a m q hsub hq)
  · intro h m hm
    exact h m hm.1

theorem max_open_exact {I W : Type} (p : Premises I W)
    (f pool : I → Prop) (q : Claim W) (hc : Cofinal p f pool) :
    (∀ m, Maximal p f pool m → Open (Basis p m) q) ↔
      (∀ a, Admissible p f pool a → Open (Basis p a) q) := by
  constructor
  · intro hm a ha
    obtain ⟨m, hmax, hs⟩ := hc a ha
    exact openness_downward p a m q hs (hm m hmax)
  · intro h m hm
    exact h m hm.1

theorem consistent_pool_greatest {I W : Type} (p : Premises I W)
    (f pool : I → Prop) (hf : Sub f pool) (hs : Sat (Basis p pool)) :
    Greatest p f pool pool :=
  ⟨⟨hf, sub_refl pool, hs⟩, fun _ h => h.2.1⟩

theorem greatest_maximal {I W : Type} (p : Premises I W)
    (f pool a : I → Prop) (h : Greatest p f pool a) :
    Maximal p f pool a :=
  ⟨h.1, fun b hb _ => h.2 b hb⟩

theorem greatest_cofinal {I W : Type} (p : Premises I W)
    (f pool a : I → Prop) (h : Greatest p f pool a) :
    Cofinal p f pool :=
  fun b hb => ⟨a, greatest_maximal p f pool a h, h.2 b hb⟩

theorem greatest_open_exact {I W : Type} (p : Premises I W)
    (f pool a : I → Prop) (q : Claim W) (h : Greatest p f pool a) :
    Open (Basis p a) q ↔ ∀ b, Admissible p f pool b → Open (Basis p b) q := by
  constructor
  · intro ho b hb
    exact openness_downward p b a q (h.2 b hb) ho
  · intro ho
    exact ho a h.1

def NoneI (_ : Bool) : Prop := False
def AllI (_ : Bool) : Prop := True
def Pos (i : Bool) : Prop := i = true
def Neg (i : Bool) : Prop := i = false
def P (i w : Bool) : Prop := w = i
def Target (w : Bool) : Prop := w = true

theorem pos_admissible : Admissible P NoneI AllI Pos := by
  refine ⟨fun _ h => False.elim h, fun _ _ => True.intro, true, ?_⟩
  intro i hi
  exact hi.symm

theorem neg_admissible : Admissible P NoneI AllI Neg := by
  refine ⟨fun _ h => False.elim h, fun _ _ => True.intro, false, ?_⟩
  intro i hi
  exact hi.symm

theorem pos_maximal : Maximal P NoneI AllI Pos := by
  refine ⟨pos_admissible, ?_⟩
  intro b hb hs i hi
  obtain ⟨w, hw⟩ := hb.2.2
  have ht := hw true (hs true rfl)
  exact (hw i hi).symm.trans ht

theorem neg_maximal : Maximal P NoneI AllI Neg := by
  refine ⟨neg_admissible, ?_⟩
  intro b hb hs i hi
  obtain ⟨w, hw⟩ := hb.2.2
  have ht := hw false (hs false rfl)
  exact (hw i hi).symm.trans ht

theorem no_greatest : ¬ ∃ a, Greatest P NoneI AllI a := by
  rintro ⟨a, ha⟩
  obtain ⟨w, hw⟩ := ha.1.2.2
  have hp := hw true (ha.2 Pos pos_admissible true rfl)
  have hn := hw false (ha.2 Neg neg_admissible false rfl)
  exact (by decide : (true : Bool) ≠ false) (hp.symm.trans hn)

theorem explicit_cofinal : Cofinal P NoneI AllI := by
  intro a ha
  obtain ⟨w, hw⟩ := ha.2.2
  cases w
  · exact ⟨Neg, neg_maximal, fun i hi => (hw i hi).symm⟩
  · exact ⟨Pos, pos_maximal, fun i hi => (hw i hi).symm⟩

theorem contested :
    (∃ a, Maximal P NoneI AllI a ∧ Entails (Basis P a) Target) ∧
    (∃ a, Maximal P NoneI AllI a ∧ Entails (Basis P a) (fun w => ¬ Target w)) := by
  constructor
  · exact ⟨Pos, pos_maximal, fun _ hw => hw true rfl⟩
  · refine ⟨Neg, neg_maximal, ?_⟩
    intro w hw hq
    have hf := hw false rfl
    exact (by decide : (false : Bool) ≠ true) (hf.symm.trans hq)

-- Universal positive verdict on maximal bases is not a positive verdict
-- on every weaker admissible base.
def OnePool (i : Bool) : Prop := i = true

theorem one_pool_sat : Sat (Basis P OnePool) :=
  ⟨true, fun _ hi => hi.symm⟩

theorem every_max_positive :
    ∀ a, Maximal P NoneI OnePool a → Entails (Basis P a) Target := by
  intro a ha w hw
  have hg := consistent_pool_greatest P NoneI OnePool
    (fun _ h => False.elim h) one_pool_sat
  have hs := ha.2 OnePool hg.1 ha.1.2.1
  exact hw true (hs true rfl)

theorem empty_admissible : Admissible P NoneI OnePool NoneI :=
  ⟨sub_refl NoneI, fun _ h => False.elim h,
   ⟨false, fun _ h => False.elim h⟩⟩

theorem empty_not_positive : ¬ Entails (Basis P NoneI) Target := by
  intro h
  have ht := h false (fun _ hi => False.elim hi)
  exact (by decide : (false : Bool) ≠ true) ht

-- Target stability: syntactic negation need not be involutive.
inductive Sentence where
  | atom
  | neg (t : Sentence)

def Stable {S : Type} (n : S → S) (base : Prop) (add : S → Prop) (t : S) : Prop :=
  base ∧ add t ∧ add (n t)

theorem stable_symmetry_if_dn {S : Type} (n : S → S) (base : Prop)
    (add : S → Prop) (t : S) (h : add (n (n t)) ↔ add t) :
    Stable n base add t ↔ Stable n base add (n t) := by
  constructor
  · rintro ⟨hb, ht, hn⟩
    exact ⟨hb, hn, h.mpr ht⟩
  · rintro ⟨hb, hn, hnn⟩
    exact ⟨hb, h.mp hnn, hn⟩

def SyntacticWarrant : Sentence → Prop
  | .atom => True
  | .neg .atom => True
  | .neg (.neg _) => False

theorem syntactic_symmetry_fails :
    Stable Sentence.neg True SyntacticWarrant Sentence.atom ∧
    ¬ Stable Sentence.neg True SyntacticWarrant (Sentence.neg Sentence.atom) :=
  ⟨⟨True.intro, True.intro, True.intro⟩, fun h => h.2.2⟩

-- Universal quantification over an empty class of warrant policies is
-- vacuous, so the class must be nonempty to avoid this defect.
def Pool {K S : Type} (k : K → Prop) (base : K → Prop)
    (add : K → S → Prop) (n : S → S) (t : S) : Prop :=
  ∀ x, k x → Stable n (base x) (add x) t

theorem empty_warrant_class {K S : Type} (base : K → Prop)
    (add : K → S → Prop) (n : S → S) (t : S) :
    Pool (fun _ => False) base add n t :=
  fun _ h => False.elim h

theorem pool_symmetry_if_dn {K S : Type} (k base : K → Prop)
    (add : K → S → Prop) (n : S → S) (t : S)
    (h : ∀ x, k x → (add x (n (n t)) ↔ add x t)) :
    Pool k base add n t ↔ Pool k base add n (n t) := by
  constructor
  · intro hp x hx
    exact (stable_symmetry_if_dn n (base x) (add x) t (h x hx)).mp (hp x hx)
  · intro hp x hx
    exact (stable_symmetry_if_dn n (base x) (add x) t (h x hx)).mpr (hp x hx)

-- A warrant function that always returns true passes target stability,
-- even when the registered premise literally is the target.
theorem constant_warrant_passes {S : Type} (n : S → S) (t : S) :
    Stable n True (fun _ => True) t :=
  ⟨True.intro, True.intro, True.intro⟩

-- Claude's profile-relative impossibility is a conditional conflict,
-- not an impossibility of reconstruction simpliciter.
theorem profile_conflict {W : Type} (g h q : Claim W)
    (hn : ∀ w, g w ↔ h w) (hc : Entails g q)
    (hs : ¬ Entails h q) : False :=
  hs (fun w hw => hc w ((hn w).mpr hw))

theorem neutral_reconstruction_possible {W : Type} (g : Claim W) :
    ∃ r : Bool → Claim W, ∀ c d w, r c w ↔ r d w :=
  ⟨fun _ => g, fun _ _ _ => Iff.rfl⟩

end OIT.MaximalAdmissibleBasis

#print axioms OIT.MaximalAdmissibleBasis.sub_refl
#print axioms OIT.MaximalAdmissibleBasis.models_reverse
#print axioms OIT.MaximalAdmissibleBasis.consequence_monotone
#print axioms OIT.MaximalAdmissibleBasis.openness_downward
#print axioms OIT.MaximalAdmissibleBasis.no_max_license_exact
#print axioms OIT.MaximalAdmissibleBasis.max_open_exact
#print axioms OIT.MaximalAdmissibleBasis.consistent_pool_greatest
#print axioms OIT.MaximalAdmissibleBasis.greatest_maximal
#print axioms OIT.MaximalAdmissibleBasis.greatest_cofinal
#print axioms OIT.MaximalAdmissibleBasis.greatest_open_exact
#print axioms OIT.MaximalAdmissibleBasis.pos_admissible
#print axioms OIT.MaximalAdmissibleBasis.neg_admissible
#print axioms OIT.MaximalAdmissibleBasis.pos_maximal
#print axioms OIT.MaximalAdmissibleBasis.neg_maximal
#print axioms OIT.MaximalAdmissibleBasis.no_greatest
#print axioms OIT.MaximalAdmissibleBasis.explicit_cofinal
#print axioms OIT.MaximalAdmissibleBasis.contested
#print axioms OIT.MaximalAdmissibleBasis.one_pool_sat
#print axioms OIT.MaximalAdmissibleBasis.every_max_positive
#print axioms OIT.MaximalAdmissibleBasis.empty_admissible
#print axioms OIT.MaximalAdmissibleBasis.empty_not_positive
#print axioms OIT.MaximalAdmissibleBasis.stable_symmetry_if_dn
#print axioms OIT.MaximalAdmissibleBasis.syntactic_symmetry_fails
#print axioms OIT.MaximalAdmissibleBasis.empty_warrant_class
#print axioms OIT.MaximalAdmissibleBasis.pool_symmetry_if_dn
#print axioms OIT.MaximalAdmissibleBasis.constant_warrant_passes
#print axioms OIT.MaximalAdmissibleBasis.profile_conflict
#print axioms OIT.MaximalAdmissibleBasis.neutral_reconstruction_possible
#eval Lean.versionString
